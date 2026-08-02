import os
import json
import gzip
import re
import asyncio
import time
import shutil
import tempfile
import secrets as _secrets
import requests
import base64
import logging
import threading
import xml.etree.ElementTree as ET
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import unquote, urljoin, urlsplit
from datetime import datetime, timedelta
from zoneinfo import ZoneInfo
from pathlib import Path
from dotenv import load_dotenv
from telegram import Update, InlineKeyboardButton, InlineKeyboardMarkup, BotCommand
from telegram.ext import (
    Application, CommandHandler, MessageHandler,
    CallbackQueryHandler, TypeHandler, filters, ContextTypes, ApplicationHandlerStop
)
from telegram.constants import ParseMode

# Load optional local configuration files before reading any environment values.
# Replit Secrets and workflow environment variables take precedence over .env.
_project_root = Path(__file__).resolve().parent.parent
load_dotenv(_project_root / ".env", override=False)
load_dotenv(Path(__file__).resolve().parent / ".env", override=False)

logging.basicConfig(
    format="%(asctime)s - %(name)s - %(levelname)s - %(message)s",
    level=logging.INFO
)
logger = logging.getLogger(__name__)

BOT_TOKEN = os.environ.get("TELEGRAM_BOT_TOKEN")
BOT_OWNER_ID = os.environ.get("BOT_OWNER_ID")
API_ID = os.environ.get("API_ID")
API_HASH = os.environ.get("API_HASH")
DATA_FOLDER = "app/assets/data"
USER_DATA_FILE = "user_data.json"
ADMINS_FILE = "admins.json"
VERIFY_TOKENS_FILE = "verify_tokens.json"
PREMIUM_FILE = "premium_users.json"
WATERMARK_URL = os.environ.get("WATERMARK_URL") or "https://iili.io/Cew1rV1.png"
WATERMARK_CACHE_FILE = os.environ.get(
    "WATERMARK_CACHE_FILE", "/tmp/dishtv_smart_watermark.png"
)
WATERMARK_POSITION_FILE = "watermark_settings.json"
PLAYLIST_URL = os.environ.get(
    "PLAYLIST_URL",
    "https://raw.githubusercontent.com/Sflex0719/m3u/refs/heads/main/Zio.m3u"
)
_tz = os.environ.get("TIMEZONE", "Asia/Kolkata")
IST = ZoneInfo(_tz)

REC_LIMIT_SECONDS = int(os.environ.get("REC_LIMIT_SECONDS", "3000"))
VERIFICATION_EXPIRY_SECONDS = int(os.environ.get("VERIFICATION_EXPIRY_SECONDS", "2400"))
RECORDING_TIMEOUT_GRACE_SECONDS = max(
    10, int(os.environ.get("RECORDING_TIMEOUT_GRACE_SECONDS", "20"))
)
RECORDING_STALL_TIMEOUT_SECONDS = max(
    8, int(os.environ.get("RECORDING_STALL_TIMEOUT_SECONDS", "15"))
)
SHORTLINK_URL = os.environ.get("SHORTLINK_URL", "https://shrinkme.io")
SHORTLINK_API = os.environ.get("SHORTLINK_API", "")
WORKING_GROUP = os.environ.get("WORKING_GROUP") or "-1003726271113"
GROUP_LINK = os.environ.get("GROUP_LINK") or "https://t.me/+-IByJV2DtJhmODBl"
BOTUSERNAME = os.environ.get("BOTUSERNAME", "")
MAX_PROCESSES = int(os.environ.get("MAX_PROCESSES", "5"))
PAID_BOT_CONTACT = os.environ.get("PAID_BOT_CONTACT", "@LS_Ower_bot")
DEFAULT_AUDIO_MODE = "multi"

def _parse_group_ids(value):
    """Parse a comma/space-separated group allowlist into Telegram IDs."""
    return {
        int(item)
        for item in re.split(r"[\s,]+", value or "")
        if item and re.fullmatch(r"-?\d+", item)
    }


# Only configured working groups are allowed. The requested working group is
# the default when WORKING_GROUP is not set; private chats remain unaffected.
AUTHORIZED_GROUP_IDS = _parse_group_ids(WORKING_GROUP)
UNAUTHORIZED_GROUP_IDS = set()
_GROUP_LEAVE_IN_PROGRESS = set()

# Active process slot counter
_active_processes = 0

# Cancellable recordings: {cancel_id: proc}
ACTIVE_RECORDINGS = {}
PENDING_RECORDINGS = {}
QUALITY_PENDING = {}
QUALITY_PENDING_TTL = 15 * 60
TELEGRAM_LOCAL_API_URL = os.environ.get("TELEGRAM_LOCAL_API_URL", "").rstrip("/")
TELEGRAM_LOCAL_API_ENABLED = bool(TELEGRAM_LOCAL_API_URL)
TELEGRAM_BOT_DOWNLOAD_LIMIT = (
    2 * 1024 * 1024 * 1024 if TELEGRAM_LOCAL_API_ENABLED else 20 * 1024 * 1024
)
TELEGRAM_BOT_UPLOAD_LIMIT = (
    2 * 1024 * 1024 * 1024 if TELEGRAM_LOCAL_API_ENABLED else 50 * 1024 * 1024
)

_channel_cache = None          # list of channel dicts
_channel_cache_ts = 0          # unix timestamp of last fetch
_CHANNEL_CACHE_TTL = 48 * 60   # refresh playlist every 48 minutes
_authenticated_stream_cache = {}
_AUTHENTICATED_STREAM_CACHE_TTL = 90

def _load_json(path, default=None):
    if os.path.exists(path):
        with open(path, "r") as f:
            return json.load(f)
    return default if default is not None else {}

def _save_json(path, data):
    with open(path, "w") as f:
        json.dump(data, f, indent=2)

def get_watermark_position():
    """Return the configured horizontal watermark mode and offset in pixels."""
    settings = _load_json(WATERMARK_POSITION_FILE, {})
    mode = settings.get("mode", "right")
    if mode not in ("left", "right"):
        mode = "right"
    try:
        offset = max(0, int(settings.get("offset", 70)))
    except (TypeError, ValueError):
        offset = 70
    return mode, offset

def save_watermark_position(mode, offset):
    _save_json(WATERMARK_POSITION_FILE, {"mode": mode, "offset": int(offset)})

def parse_pixel_value(value):
    """Parse a non-negative pixel value such as 70px or 70."""
    match = re.fullmatch(r"(\d+)\s*px?", value.strip(), re.IGNORECASE)
    return int(match.group(1)) if match else None


def _get_watermark_input() -> str:
    """Return a local watermark path so FFmpeg does not fetch it repeatedly."""
    if not WATERMARK_URL:
        return ""
    if not WATERMARK_URL.lower().startswith(("http://", "https://")):
        return WATERMARK_URL
    if os.path.exists(WATERMARK_CACHE_FILE) and os.path.getsize(WATERMARK_CACHE_FILE) > 1024:
        return WATERMARK_CACHE_FILE

    response = requests.get(WATERMARK_URL, timeout=15)
    response.raise_for_status()
    if not response.content:
        raise RuntimeError("Watermark download returned an empty file.")
    cache_dir = os.path.dirname(WATERMARK_CACHE_FILE)
    if cache_dir:
        os.makedirs(cache_dir, exist_ok=True)
    temp_path = f"{WATERMARK_CACHE_FILE}.{os.getpid()}.tmp"
    with open(temp_path, "wb") as watermark_file:
        watermark_file.write(response.content)
    os.replace(temp_path, WATERMARK_CACHE_FILE)
    return WATERMARK_CACHE_FILE


def telegram_limit_text():
    """Return the active Telegram Bot API file limit for user-facing messages."""
    return "2 GB" if TELEGRAM_LOCAL_API_ENABLED else "20 MB"


def telegram_upload_limit_text():
    """Return the active Telegram upload limit for user-facing messages."""
    return "2 GB" if TELEGRAM_LOCAL_API_ENABLED else "50 MB"

def get_user_data():
    return _load_json(USER_DATA_FILE, {})

def save_user_data(data):
    _save_json(USER_DATA_FILE, data)

def get_admins():
    return _load_json(ADMINS_FILE, {})

def save_admins(data):
    _save_json(ADMINS_FILE, data)

def get_verify_tokens():
    return _load_json(VERIFY_TOKENS_FILE, {})

def save_verify_tokens(data):
    _save_json(VERIFY_TOKENS_FILE, data)

# ── Premium helpers ────────────────────────────

def get_premium_users():
    return _load_json(PREMIUM_FILE, {})

def save_premium_users(data):
    _save_json(PREMIUM_FILE, data)

def is_premium(user_id):
    users = get_premium_users()
    entry = users.get(str(user_id))
    if not entry:
        return False
    if str(entry.get("plan", "")).strip().lower() == "lifetime":
        return True
    expires_at = entry.get("expires_at")
    if not expires_at:
        return False
    try:
        return datetime.now(IST) < datetime.fromisoformat(expires_at)
    except (TypeError, ValueError):
        return False

def parse_duration_str(duration_str):
    """Parse duration like 30m, 1h, 1D, 28D → timedelta."""
    duration_str = duration_str.strip()
    match = re.match(r"^(\d+)([mMhHdD])$", duration_str)
    if not match:
        return None
    value = int(match.group(1))
    unit = match.group(2).lower()
    if unit == "m":
        return timedelta(minutes=value)
    elif unit == "h":
        return timedelta(hours=value)
    elif unit == "d":
        return timedelta(days=value)
    return None

def is_verified(user_id):
    tokens = get_verify_tokens()
    entry = tokens.get(str(user_id))
    if not entry:
        return False
    verified_at = entry.get("verified_at")
    if not verified_at:
        return False
    elapsed = (datetime.now(IST) - datetime.fromisoformat(verified_at)).total_seconds()
    return elapsed < VERIFICATION_EXPIRY_SECONDS

def generate_verify_token(user_id):
    token = _secrets.token_hex(16)
    tokens = get_verify_tokens()
    tokens[str(user_id)] = {
        "token": token,
        "created_at": datetime.now(IST).isoformat(),
        "verified_at": None,
    }
    save_verify_tokens(tokens)
    return token

def mark_verified(user_id, token):
    tokens = get_verify_tokens()
    entry = tokens.get(str(user_id))
    if not entry or entry.get("token") != token:
        return False
    # Token must be used within 15 minutes of generation
    created_at = datetime.fromisoformat(entry["created_at"])
    if (datetime.now(IST) - created_at).total_seconds() > 900:
        return False
    entry["verified_at"] = datetime.now(IST).isoformat()
    save_verify_tokens(tokens)
    return True

def shorten_url(long_url):
    if not SHORTLINK_API:
        return long_url
    try:
        api_base = SHORTLINK_URL.rstrip("/")
        resp = requests.get(
            f"{api_base}/api",
            params={"api": SHORTLINK_API, "url": long_url},
            timeout=10
        )
        data = resp.json()
        # shortxlinks.in / ShrinkMe: try all common response fields
        short = (
            data.get("shortenedUrl")
            or data.get("link")
            or (data.get("shortenedUrl") if data.get("status") == "success" else None)
            or data.get("short_url")
            or data.get("url")
        )
        return short if short else long_url
    except Exception:
        return long_url

def is_owner(user_id):
    if not BOT_OWNER_ID:
        return False
    return str(user_id) == str(BOT_OWNER_ID)

def is_admin(user_id):
    admins = get_admins()
    return str(user_id) in admins

def get_user_role(user_id):
    if is_owner(user_id):
        return "owner"
    if is_admin(user_id):
        return "admin"
    return "user"


async def leave_unauthorized_group(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Enforce group access and leave unauthorized groups automatically."""
    chat = update.effective_chat
    if not chat:
        return

    if chat.type == "private":
        user = update.effective_user
        if not user or is_owner(user.id) or is_premium(user.id):
            return

        display_name = f"@{user.username}" if user.username else (user.first_name or "User")
        join_markup = InlineKeyboardMarkup([[
            InlineKeyboardButton("🔗 Join Group", url=GROUP_LINK)
        ]])
        await context.bot.send_message(
            chat_id=chat.id,
            text=(
                f"👋 Hi {display_name}\n"
                f"User ID: `{user.id}`\n\n"

{