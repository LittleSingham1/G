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
                "This bot works only in our official group.\n"
                "Owner and Premium users can use the bot in private chat.\n"
                "Normal users and Admins must use the official group.\n\n"
                "👉 Please join the group below to use this bot."
            ),
            reply_markup=join_markup,
            parse_mode=ParseMode.MARKDOWN,
        )
        raise ApplicationHandlerStop

    if chat.type not in ("group", "supergroup"):
        return
    if chat.id in AUTHORIZED_GROUP_IDS and chat.id not in UNAUTHORIZED_GROUP_IDS:
        return

    if chat.id not in _GROUP_LEAVE_IN_PROGRESS:
        _GROUP_LEAVE_IN_PROGRESS.add(chat.id)
        try:
            logger.warning(
                "Unauthorized group %s detected; leaving automatically.",
                chat.id,
            )
            await context.bot.leave_chat(chat_id=chat.id)
            logger.info("Left unauthorized group %s.", chat.id)
        except Exception:
            logger.exception("Could not leave unauthorized group %s.", chat.id)
        finally:
            _GROUP_LEAVE_IN_PROGRESS.discard(chat.id)

    # Do not allow any command/message handler to process this group update.
    raise ApplicationHandlerStop

# ── Credential helpers ─────────────────────────

def load_credentials():
    creds_path = os.path.join(DATA_FOLDER, "creds.jtv")
    key_path = os.path.join(DATA_FOLDER, "credskey.jtv")
    if not os.path.exists(creds_path) or not os.path.exists(key_path):
        return None
    with open(key_path, "r") as f:
        key = int(f.read().strip())
    with open(creds_path, "r") as f:
        enc = f.read().strip()
    decoded = base64.b64decode(enc).decode("latin-1")
    decrypted = "".join(chr(ord(c) - key) for c in decoded)
    return json.loads(decrypted)

def save_credentials(jio_data, mobile):
    u_name = encrypt_data(mobile, "TS-JIOTV")
    os.makedirs(DATA_FOLDER, exist_ok=True)
    with open(os.path.join(DATA_FOLDER, "creds.jtv"), "w") as f:
        f.write(encrypt_data(json.dumps(jio_data), u_name))
    with open(os.path.join(DATA_FOLDER, "credskey.jtv"), "w") as f:
        f.write(u_name)
    invalidate_stream_caches()


def invalidate_stream_caches():
    """Drop playlist and authenticated playback data after login/session changes."""
    global _channel_cache, _channel_cache_ts
    _channel_cache = None
    _channel_cache_ts = 0
    _authenticated_stream_cache.clear()

def encrypt_data(data, key):
    key = int(key)
    enc = "".join(chr(ord(c) + key) for c in data)
    return base64.b64encode(enc.encode("latin-1")).decode()

# ── JioTV API helpers ──────────────────────────

def parse_m3u(text):
    """Parse an M3U playlist into a list of channel dicts compatible with the rest of the bot."""
    channels = []
    lines = text.splitlines()
    i = 0
    while i < len(lines):
        line = lines[i].strip()
        if line.startswith("#EXTINF"):
            # Extract tvg attributes from the EXTINF line
            channel_id = re.search(r'tvg-id="([^"]*)"', line)
            channel_name = re.search(r'tvg-name="([^"]*)"', line)
            logo = re.search(r'tvg-logo="([^"]*)"', line)
            group = re.search(r'group-title="([^"]*)"', line)

            channel_id = channel_id.group(1) if channel_id else ""
            channel_name = channel_name.group(1) if channel_name else ""
            logo = logo.group(1) if logo else ""
            group = group.group(1) if group else "Other"

            # Collect KODIPROP / EXTVLCOPT / EXTHTTP lines and stream URL
            license_key = ""
            user_agent = ""
            cookie = ""
            stream_url = ""
            i += 1
            while i < len(lines):
                nxt = lines[i].strip()
                if nxt.startswith("#KODIPROP:inputstream.adaptive.license_key="):
                    license_key = nxt.split("=", 1)[1]
                elif nxt.startswith("#EXTVLCOPT:http-user-agent="):
                    user_agent = nxt.split("=", 1)[1]
                elif nxt.startswith("#EXTHTTP:"):
                    try:
                        http_data = json.loads(nxt[len("#EXTHTTP:"):])
                        cookie = http_data.get("cookie", "")
                    except Exception:
                        pass
                elif nxt and not nxt.startswith("#"):
                    stream_url = nxt
                    i += 1
                    break
                i += 1

            if channel_name and stream_url:
                channels.append({
                    "channel_id": channel_id,
                    "channel_name": channel_name,
                    "channelCategoryId": group,
                    "isCatchupAvailable": "False",
                    "logoUrl": logo,
                    "stream_url": stream_url,
                    "license_key": license_key,
                    "user_agent": user_agent,
                    "cookie": cookie,
                })
        else:
            i += 1
    return channels


def get_channels(force_refresh=False):
    global _channel_cache, _channel_cache_ts
    now = time.time()
    if not force_refresh and _channel_cache and (now - _channel_cache_ts) < _CHANNEL_CACHE_TTL:
        return _channel_cache
    resp = requests.get(PLAYLIST_URL, timeout=15)
    resp.raise_for_status()
    _channel_cache = parse_m3u(resp.text)
    _channel_cache_ts = now
    return _channel_cache

def find_channel(name_query, force_refresh=False):
    channels = get_channels(force_refresh=force_refresh)
    q = name_query.lower().strip()
    for c in channels:
        if c["channel_name"].lower() == q:
            return c
    for c in channels:
        if q in c["channel_name"].lower():
            return c
    return None

def refresh_channel(channel):
    """Refresh signed playlist data immediately before a recording."""
    try:
        fresh = find_channel(channel.get("channel_name", ""), force_refresh=True)
        fresh = fresh or channel
        authenticated = get_authenticated_live_stream(fresh)
        if authenticated and authenticated.get("stream_url"):
            fresh = dict(fresh)
            for key, value in authenticated.items():
                if value:
                    fresh[key] = value
        return fresh
    except Exception:
        return channel


def _parse_dash_duration(value: str) -> int | None:
    """Parse the simple PT... ISO-8601 durations used by DASH MPDs."""
    match = re.fullmatch(
        r"PT(?:(?P<hours>\d+(?:\.\d+)?)H)?"
        r"(?:(?P<minutes>\d+(?:\.\d+)?)M)?"
        r"(?:(?P<seconds>\d+(?:\.\d+)?)S)?",
        str(value or ""),
        re.IGNORECASE,
    )
    if not match:
        return None
    return round(
        float(match.group("hours") or 0) * 3600
        + float(match.group("minutes") or 0) * 60
        + float(match.group("seconds") or 0)
    )


def _inspect_dash_manifest(manifest: str) -> dict:
    """Summarize the DVR window and segment timelines in a DASH MPD."""
    namespace = {"dash": "urn:mpeg:dash:schema:mpd:2011"}
    root = ET.fromstring(manifest)
    timelines = root.findall(".//dash:SegmentTimeline", namespace)
    segment_counts = []
    open_repeat = False
    for timeline in timelines:
        count = 0
        for segment in timeline.findall("dash:S", namespace):
            repeat = int(segment.attrib.get("r", "0"))
            if repeat < 0:
                open_repeat = True
                count += 1
            else:
                count += repeat + 1
        segment_counts.append(count)
    return {
        "type": root.attrib.get("type", "unknown"),
        "minimum_update": root.attrib.get("minimumUpdatePeriod", ""),
        "timeshift_seconds": _parse_dash_duration(
            root.attrib.get("timeShiftBufferDepth", "")
        ),
        "timeline_count": len(timelines),
        "segment_count": max(segment_counts or [0]),
        "open_repeat": open_repeat,
        "has_segment_template": bool(
            root.findall(".//dash:SegmentTemplate", namespace)
        ),
        "has_segment_list": bool(root.findall(".//dash:SegmentList", namespace)),
    }


def _fetch_dash_manifest(channel: dict) -> str:
    headers = {}
    if channel.get("cookie"):
        headers["Cookie"] = channel["cookie"]
    if channel.get("user_agent"):
        headers["User-Agent"] = channel["user_agent"]
    response = requests.get(channel["stream_url"], headers=headers, timeout=15)
    response.raise_for_status()
    return response.text


def _expand_dash_timeline(timeline):
    """Expand DASH S/r entries into (timestamp, duration) pairs."""
    segments = []
    current_time = None
    entries = list(timeline.findall("{urn:mpeg:dash:schema:mpd:2011}S"))
    for index, entry in enumerate(entries):
        if entry.get("t") is not None:
            current_time = int(entry.get("t"))
        if current_time is None:
            current_time = 0
        duration = int(entry.get("d"))
        repeat = int(entry.get("r", "0"))
        if repeat < 0:
            next_time = None
            for future in entries[index + 1:]:
                if future.get("t") is not None:
                    next_time = int(future.get("t"))
                    break
            repeat = (
                max(0, (next_time - current_time) // duration - 1)
                if next_time is not None else 0
            )
        for _ in range(repeat + 1):
            segments.append((current_time, duration))
            current_time += duration
    return segments


def _format_dash_duration(seconds: float) -> str:
    seconds = max(0, seconds)
    whole = int(seconds)
    millis = int(round((seconds - whole) * 1000))
    if millis >= 1000:
        whole += 1
        millis = 0
    if millis:
        return f"PT{whole}.{millis:03d}S"
    return f"PT{whole}S"


def _create_static_dash_mpd(
    channel: dict,
    start_h: int,
    start_m: int,
    end_h: int,
    end_m: int,
    output_path: str,
) -> tuple[str, int, str]:
    """Create a static MPD containing a requested portion of the DVR window."""
    manifest = _fetch_dash_manifest(channel)
    namespace_uri = "urn:mpeg:dash:schema:mpd:2011"
    namespace = {"dash": namespace_uri}
    root = ET.fromstring(manifest)
    now_local = datetime.now(IST)
    start_local = now_local.replace(
        hour=start_h, minute=start_m, second=0, microsecond=0
    )
    end_local = now_local.replace(
        hour=end_h, minute=end_m, second=0, microsecond=0
    )
    if end_local <= start_local:
        end_local += timedelta(days=1)
    requested_start = start_local.timestamp()
    requested_end = end_local.timestamp()

    timeline_templates = []
    for adaptation in root.findall(".//dash:AdaptationSet", namespace):
        template = adaptation.find("dash:SegmentTemplate", namespace)
        if template is None:
            continue
        for timeline in template.findall("dash:SegmentTimeline", namespace):
            timeline_templates.append((template, timeline))
    timelines = [timeline for _, timeline in timeline_templates]
    if not timelines:
        raise ValueError("Is MPD mein SegmentTimeline available nahi hai.")

    available_ranges = []
    selected_duration = 0.0
    for segment_template, timeline in timeline_templates:
        timescale = int(segment_template.get("timescale", "1"))
        segments = _expand_dash_timeline(timeline)
        if not segments:
            continue
        available_ranges.append((
            segments[0][0] / timescale,
            (segments[-1][0] + segments[-1][1]) / timescale,
        ))
        selected = [
            item for item in segments
            if item[0] / timescale < requested_end
            and (item[0] + item[1]) / timescale > requested_start
        ]
        if not selected:
            continue
        selected_duration = max(
            selected_duration,
            (selected[-1][0] + selected[-1][1] - selected[0][0]) / timescale,
        )
        timeline.clear()
        for index, (timestamp, duration) in enumerate(selected):
            attrs = {"d": str(duration)}
            if index == 0:
                attrs["t"] = str(timestamp)
            ET.SubElement(timeline, f"{{{namespace_uri}}}S", attrs)
        segment_template.set("presentationTimeOffset", str(selected[0][0]))

    if not available_ranges:
        raise ValueError("MPD timeline empty hai.")
    available_start = min(item[0] for item in available_ranges)
    available_end = max(item[1] for item in available_ranges)
    if requested_start < available_start or requested_end > available_end + 3:
        available_start_local = datetime.fromtimestamp(available_start, tz=IST)
        available_end_local = datetime.fromtimestamp(available_end, tz=IST)
        raise ValueError(
            "Requested time DVR window ke bahar hai. Available range: "
            f"{available_start_local:%I:%M %p} - {available_end_local:%I:%M %p}."
        )
    if selected_duration <= 0:
        raise ValueError("Requested time ke segments MPD mein nahi mile.")

    root.set("type", "static")
    for attribute in (
        "availabilityStartTime", "publishTime", "minimumUpdatePeriod",
        "timeShiftBufferDepth",
    ):
        root.attrib.pop(attribute, None)
    root.set("mediaPresentationDuration", _format_dash_duration(selected_duration))
    base_url = urljoin(channel["stream_url"], "dash/")
    for base in root.findall(".//dash:BaseURL", namespace):
        base.text = base_url
    ET.register_namespace("", namespace_uri)
    tree = ET.ElementTree(root)
    tree.write(output_path, encoding="utf-8", xml_declaration=True)
    return output_path, max(1, round(selected_duration)), _format_dash_duration(selected_duration)


def _dvr_manifest_wait_seconds(error, past_range):
    """Wait briefly when only the requested end is ahead of the live DVR edge."""
    match = re.search(
        r"Available range:\s*(\d{1,2}:\d{2}\s*[AP]M)\s*-\s*"
        r"(\d{1,2}:\d{2}\s*[AP]M)",
        str(error),
        re.IGNORECASE,
    )
    if not match:
        return 0
    available_start = parse_time(match.group(1))
    available_end = parse_time(match.group(2))
    if available_start[0] is None or available_end[0] is None:
        return 0

    def minutes(hour, minute):
        return hour * 60 + minute

    requested_start = minutes(past_range[0], past_range[1])
    requested_end = minutes(past_range[2], past_range[3])
    if requested_end <= requested_start:
        requested_end += 24 * 60
    available_start_minutes = minutes(*available_start)
    available_end_minutes = minutes(*available_end)
    if available_end_minutes <= available_start_minutes:
        available_end_minutes += 24 * 60
    if requested_start < available_start_minutes:
        return 0

    end_gap = requested_end - available_end_minutes
    if 0 < end_gap <= 3:
        return min(180, end_gap * 60 + 8)
    return 0


class _DashProxyHandler(BaseHTTPRequestHandler):
    """Serve a trimmed local MPD and authenticated DASH children."""

    def do_GET(self):
        proxy = self.server.dash_proxy
        request_path = urlsplit(self.path).path
        if request_path == "/selected_dvr.mpd":
            try:
                with open(proxy["mpd_path"], "rb") as manifest_file:
                    payload = manifest_file.read()
                content_type = "application/dash+xml"
            except OSError:
                self.send_error(404)
                return
        elif request_path.startswith("/dash/"):
            relative_path = unquote(request_path[len("/dash/"):])
            upstream_url = urljoin(proxy["base_url"], relative_path)
            try:
                response = requests.get(
                    upstream_url,
                    headers=proxy["headers"],
                    timeout=(10, 45),
                )
                payload = response.content
                if response.status_code != 200:
                    self.send_response(response.status_code)
                    self.send_header("Content-Length", str(len(payload)))
                    self.end_headers()
                    self.wfile.write(payload)
                    return
                content_type = response.headers.get(
                    "Content-Type", "application/octet-stream"
                )
            except requests.RequestException as exc:
                self.send_error(502, str(exc)[:160])
                return
        else:
            self.send_error(404)
            return

        self.send_response(200)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(payload)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(payload)

    def log_message(self, *_args):
        return


def _start_dash_proxy(mpd_path: str, channel: dict):
    """Start an authenticated local proxy for FFmpeg's nested DASH requests."""
    server = ThreadingHTTPServer(("127.0.0.1", 0), _DashProxyHandler)
    server.dash_proxy = {
        "mpd_path": mpd_path,
        "base_url": urljoin(channel["stream_url"], "dash/"),
        "headers": {
            key: value for key, value in {
                "Cookie": channel.get("cookie", ""),
                "User-Agent": channel.get("user_agent", ""),
            }.items() if value
        },
    }
    thread = threading.Thread(
        target=server.serve_forever,
        name="dash-recording-proxy",
        daemon=True,
    )
    thread.start()
    return server, f"http://127.0.0.1:{server.server_port}/selected_dvr.mpd"


def _set_static_mpd_base_url(mpd_path: str, base_url: str):
    namespace_uri = "urn:mpeg:dash:schema:mpd:2011"
    namespace = {"dash": namespace_uri}
    tree = ET.parse(mpd_path)
    root = tree.getroot()
    for base in root.findall(".//dash:BaseURL", namespace):
        base.text = base_url
    ET.register_namespace("", namespace_uri)
    tree.write(mpd_path, encoding="utf-8", xml_declaration=True)


async def _test_live_start_index(channel: dict, start_index: int) -> tuple[str, str]:
    """Test the HLS-only option against the current channel input."""
    stream_url = channel.get("stream_url", "")
    cookie = channel.get("cookie", "")
    user_agent = channel.get("user_agent", "")
    license_url = channel.get("license_key", "")
    cmd = ["ffmpeg", "-hide_banner", "-loglevel", "error", "-nostdin", "-y"]
    if cookie or user_agent:
        headers = ""
        if cookie:
            headers += f"Cookie: {cookie}\r\n"
        if user_agent:
            headers += f"User-Agent: {user_agent}\r\n"
        cmd += ["-headers", headers]
    if user_agent:
        cmd += ["-user_agent", user_agent]
    if cookie:
        cmd += ["-cookies", cookie]
    if license_url:
        key_hex = await asyncio.get_running_loop().run_in_executor(
            None, _fetch_cenc_key, stream_url, license_url, cookie, user_agent
        )
        if key_hex:
            cmd += ["-cenc_decryption_key", key_hex]
    cmd += [
        "-live_start_index", str(start_index),
        "-rw_timeout", "8000000",
        "-i", stream_url,
        "-map", "0:v:0",
        "-t", "1",
        "-f", "null",
        "-",
    ]
    try:
        proc = await asyncio.create_subprocess_exec(
            *cmd,
            stdout=asyncio.subprocess.DEVNULL,
            stderr=asyncio.subprocess.PIPE,
        )
        try:
            _, stderr = await asyncio.wait_for(proc.communicate(), timeout=15)
        except asyncio.TimeoutError:
            proc.kill()
            await proc.wait()
            return "timeout", "FFmpeg test 15 seconds mein complete nahi hua."
    except OSError as exc:
        return "error", str(exc)

    error_text = stderr.decode(errors="replace").strip()
    if proc.returncode == 0:
        return "accepted", "FFmpeg ne option accept kiya."
    if "live_start_index" in error_text.lower():
        return "unsupported", error_text[-500:]
    return "failed", error_text[-500:] or f"FFmpeg exit code {proc.returncode}."


def get_epg(channel_id, offset=0):
    url = f"https://jiotvapi.cdn.jio.com/apis/v1.3/getepg/get?offset={offset}&channel_id={channel_id}&langId=6"
    headers = {"user-agent": "okhttp/4.12.13", "Accept-Encoding": "gzip"}
    resp = requests.get(url, headers=headers, timeout=10)
    if resp.status_code == 200:
        try:
            data = gzip.decompress(resp.content)
            return json.loads(data)
        except Exception:
            try:
                return resp.json()
            except Exception:
                return None
    return None

def parse_time(time_str):
    time_str = time_str.strip().upper()
    for fmt in ["%I:%M%p", "%I:%M %p", "%H:%M"]:
        try:
            t = datetime.strptime(time_str, fmt)
            return t.hour, t.minute
        except ValueError:
            continue
    return None, None


def _requested_range_datetimes(time_range):
    """Resolve a parsed HH:MM range against today's local date."""
    now = datetime.now(IST)
    start_h, start_m, end_h, end_m = time_range
    start = now.replace(hour=start_h, minute=start_m, second=0, microsecond=0)
    end = now.replace(hour=end_h, minute=end_m, second=0, microsecond=0)
    if end <= start:
        end += timedelta(days=1)
    return start, end, now


def find_program_in_epg(channel_id, start_h, start_m, end_h, end_m):
    for offset in [0, -1, 1]:
        epg = get_epg(channel_id, offset)
        if not epg:
            continue
        for program in epg.get("epg", []):
            try:
                start_ts = int(program.get("startEpoch", 0))
                end_ts = int(program.get("endEpoch", 0))
                p_start = datetime.fromtimestamp(start_ts, tz=IST)
                p_end = datetime.fromtimestamp(end_ts, tz=IST)
                if p_start.hour == start_h and p_start.minute == start_m:
                    return program, p_start, p_end
                if p_end.hour == end_h and p_end.minute == end_m:
                    return program, p_start, p_end
            except Exception:
                continue
    return None, None, None

def jio_headers_from_creds(creds):
    return {
        "appname": "RJIL_JioTV",
        "os": "android",
        "devicetype": "phone",
        "content-type": "application/json",
        "user-agent": "okhttp/3.14.9"
    }

def send_jio_otp_api(mobile):
    url = "https://jiotvapi.media.jio.com/userservice/apis/v1/loginotp/send"
    headers = {
        "appname": "RJIL_JioTV",
        "os": "android",
        "devicetype": "phone",
        "content-type": "application/json",
        "user-agent": "okhttp/3.14.9"
    }
    payload = {"number": base64.b64encode(f"+91{mobile}".encode()).decode()}
    resp = requests.post(url, json=payload, headers=headers, timeout=10)
    if resp.status_code == 204:
        return {"status": "success", "message": "OTP sent successfully"}
    try:
        data = resp.json()
        return {"status": "error", "message": data.get("message", f"Error code {resp.status_code}")}
    except Exception:
        return {"status": "error", "message": f"Unknown error: {resp.status_code}"}

def verify_jio_otp_api(mobile, otp):
    url = "https://jiotvapi.media.jio.com/userservice/apis/v1/loginotp/verify"
    headers = {
        "appname": "RJIL_JioTV",
        "os": "android",
        "devicetype": "phone",
        "content-type": "application/json",
        "user-agent": "okhttp/3.14.9"
    }
    payload = {
        "number": base64.b64encode(f"+91{mobile}".encode()).decode(),
        "otp": otp,
        "deviceInfo": {
            "consumptionDeviceName": "RMX1945",
            "info": {
                "type": "android",
                "platform": {"name": "RMX1945"},
                "androidId": "tsjiotvbot123456"
            }
        }
    }
    resp = requests.post(url, json=payload, headers=headers, timeout=10)
    try:
        data = resp.json()
    except Exception:
        return {"status": "error", "message": f"Parse error: {resp.status_code}"}
    if data.get("ssoToken"):
        save_credentials(data, mobile)
        return {"status": "success", "message": "Login successful!"}
    msg = data.get("message", "")
    if not msg and "errors" in data and data["errors"]:
        msg = data["errors"][-1].get("message", "")
    return {"status": "error", "message": msg or f"Verify failed: {resp.status_code}"}

# ── Stream URL builders ────────────────────────

def get_stream_url(channel_id, creds=None):
    """Return (stream_url, cookie, user_agent) for a channel from the M3U playlist."""
    channels = get_channels()
    for ch in channels:
        if str(ch["channel_id"]) == str(channel_id):
            return ch.get("stream_url"), ch.get("cookie", ""), ch.get("user_agent", "")
    return None, "", ""


def _playback_headers(creds, channel_id):
    user = creds.get("sessionAttributes", {}).get("user", {})
    subscriber_id = user.get("subscriberId", "")
    return {
        "Host": "jiotvapi.media.jio.com",
        "Content-Type": "application/x-www-form-urlencoded",
        "appkey": "NzNiMDhlYzQyNjJm",
        "channel_id": str(channel_id),
        "userid": subscriber_id,
        "crmid": subscriber_id,
        "deviceId": creds.get("deviceId", ""),
        "devicetype": "phone",
        "isott": "true",
        "languageId": "6",
        "lbcookie": "1",
        "os": "android",
        "dm": "Xiaomi 22101316UP",
        "osversion": "14",
        "accesstoken": creds.get("authToken", ""),
        "subscriberid": subscriber_id,
        "uniqueId": user.get("unique", ""),
        "usergroup": "tvYR7NSNn7rymo3F",
        "User-Agent": "okhttp/4.12.13",
        "versionCode": "452",
    }


def _playback_value(result, *names):
    """Find a playback field in the API's occasionally varying response shape."""
    if isinstance(result, dict):
        for name in names:
            value = result.get(name)
            if isinstance(value, str) and value:
                return value
        for value in result.values():
            found = _playback_value(value, *names)
            if found:
                return found
    return ""


def get_authenticated_live_stream(channel):
    """Get a fresh signed live stream using the logged-in JioTV session."""
    creds = load_credentials()
    channel_id = channel.get("channel_id")
    if not creds or not creds.get("authToken") or not channel_id:
        return None

    cache_key = str(channel_id)
    cached = _authenticated_stream_cache.get(cache_key)
    if cached and time.time() - cached["created_at"] < _AUTHENTICATED_STREAM_CACHE_TTL:
        return dict(cached["stream"])

    user = creds.get("sessionAttributes", {}).get("user", {})
    payload = (
        "stream_type=Live"
        f"&channel_id={channel_id}"
        "&programId=0&showtime=000000&srno=0&begin=&end="
    )
    try:
        response = requests.post(
            "https://jiotvapi.media.jio.com/playback/apis/v1/geturl?langId=6",
            data=payload,
            headers=_playback_headers(creds, channel_id),
            timeout=12,
        )
        response.raise_for_status()
        data = response.json()
        if not isinstance(data, dict):
            return None
        if str(data.get("code", 200)) not in ("200", "None"):
            return None
        result = data.get("result", data)
        stream_url = (
            result if isinstance(result, str)
            else _playback_value(
                result, "url", "streamUrl", "stream_url", "playbackUrl",
                "playback_url", "manifestUrl", "manifest_url",
            )
        )
        if not stream_url:
            return None

        cookie = (
            _playback_value(result, "cookie", "cookies", "httpCookie")
            or "; ".join(
                f"{key}={value}" for key, value in response.cookies.get_dict().items()
            )
        )
        user_agent = _playback_value(result, "userAgent", "user_agent") or channel.get(
            "user_agent", "JioTV.Plus/2.3.1_2041 (Linux;Android 14) AndroidXMedia3/1.4.0"
        )
        license_key = _playback_value(
            result, "licenseKey", "license_key", "licenseUrl", "license_url"
        )
        stream = {
            "stream_url": stream_url,
            "cookie": cookie,
            "user_agent": user_agent,
            "license_key": license_key or channel.get("license_key", ""),
        }
        _authenticated_stream_cache[cache_key] = {
            "created_at": time.time(),
            "stream": stream,
        }
        return dict(stream)
    except (requests.RequestException, ValueError, TypeError):
        return None


def get_catchup_url(channel_id, srno, begin, end, creds):
    access_token = creds.get("authToken", "")
    crm = creds.get("sessionAttributes", {}).get("user", {}).get("subscriberId", "")
    unique_id = creds.get("sessionAttributes", {}).get("user", {}).get("unique", "")
    device_id = creds.get("deviceId", "")
    post_data = f"stream_type=Catchup&channel_id={channel_id}&programId={srno}&showtime=000000&srno={srno}&begin={begin}&end={end}"
    headers = _playback_headers(creds, channel_id)
    headers["srno"] = str(srno)
    resp = requests.post(
        "https://jiotvapi.media.jio.com/playback/apis/v1/geturl?langId=6",
        data=post_data, headers=headers, timeout=10
    )
    data = resp.json()
    if data.get("code") == 200:
        return data.get("result")
    return None

# ── Role decorators ────────────────────────────

def owner_only(func):
    async def wrapper(update: Update, context: ContextTypes.DEFAULT_TYPE):
        uid = update.effective_user.id
        if not is_owner(uid):
            await update.message.reply_text("❌ Sirf Owner yeh command use kar sakta hai.")
            return
        return await func(update, context)
    return wrapper

def owner_admin_only(func):
    async def wrapper(update: Update, context: ContextTypes.DEFAULT_TYPE):
        uid = update.effective_user.id
        if not is_owner(uid) and not is_admin(uid):
            await update.message.reply_text("❌ Sirf Owner ya Admin yeh command use kar sakte hain.")
            return
        return await func(update, context)
    return wrapper

def require_login(func):
    async def wrapper(update: Update, context: ContextTypes.DEFAULT_TYPE):
        if not load_credentials():
            await update.message.reply_text(
                "❌ JioTV login nahi hai.\nPehle `/login <mobile>` se OTP verify karo.",
                parse_mode=ParseMode.MARKDOWN
            )
            return
        return await func(update, context)
    return wrapper

def require_verification(func):
    async def wrapper(update: Update, context: ContextTypes.DEFAULT_TYPE):
        uid = update.effective_user.id
        if is_owner(uid) or is_admin(uid) or is_premium(uid):
            return await func(update, context)
        if not is_verified(uid):
            await update.message.reply_text(
                "🔐 *Access ke liye verification zaroori hai!*\n\n"
                "Command: `/verify`",
                parse_mode=ParseMode.MARKDOWN
            )
            return
        return await func(update, context)
    return wrapper


@require_verification
async def di_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Diagnose a DASH manifest and optionally validate a DVR time range."""
    full_text = " ".join(context.args).strip()
    timerange_match = re.match(
        r"^(.+?)\s+-t\s+(\d{1,2}:\d{2}\s*[APap][Mm])\s*-\s*"
        r"(\d{1,2}:\d{2}\s*[APap][Mm])$",
        full_text,
    )
    selected_range = None
    if timerange_match:
        channel_name = timerange_match.group(1).strip()
        start_time_str = timerange_match.group(2).strip()
        end_time_str = timerange_match.group(3).strip()
        start_h, start_m = parse_time(start_time_str)
        end_h, end_m = parse_time(end_time_str)
        if start_h is None or end_h is None:
            await update.message.reply_text(
                "❌ Time format sahi nahi. Example: `/di Pogo -t 07:15PM - 07:20PM`",
                parse_mode=ParseMode.MARKDOWN,
            )
            return
        selected_range = (start_h, start_m, end_h, end_m)
        range_label = f"{start_time_str} - {end_time_str}"
    else:
        channel_name = full_text or "Pogo"
        range_label = ""
    channel = refresh_channel(find_channel(channel_name, force_refresh=True) or {})
    if not channel.get("stream_url"):
        await update.message.reply_text(
            f"❌ `{channel_name}` ka MPD nahi mila.",
            parse_mode=ParseMode.MARKDOWN,
        )
        return

    status_message = await update.message.reply_text(
        f"🔎 *{channel['channel_name']} MPD diagnostic…*",
        parse_mode=ParseMode.MARKDOWN,
    )
    try:
        manifest = await asyncio.get_running_loop().run_in_executor(
            None, _fetch_dash_manifest, channel
        )
        info = _inspect_dash_manifest(manifest)
        test_status, test_detail = await _test_live_start_index(channel, -600)
        selected_seconds = None
        if selected_range:
            with tempfile.NamedTemporaryFile(suffix=".mpd") as selected_mpd:
                _, selected_seconds, _ = _create_static_dash_mpd(
                    channel, *selected_range, selected_mpd.name
                )
    except (ET.ParseError, requests.RequestException, ValueError) as exc:
        await status_message.edit_text(
            f"❌ MPD diagnostic failed:\n`{str(exc)[:800]}`",
            parse_mode=ParseMode.MARKDOWN,
        )
        return

    timeshift = (
        f"{info['timeshift_seconds'] // 60} min"
        if info["timeshift_seconds"] is not None
        else "unknown"
    )
    if test_status == "accepted":
        option_result = "✅ `-live_start_index -600` accepted"
    elif test_status == "unsupported":
        option_result = (
            "❌ `-live_start_index` unsupported for this MPD "
            "(this is a DASH input, not HLS)"
        )
    elif test_status == "timeout":
        option_result = "⚠️ Option test timed out"
    else:
        option_result = f"❌ Option test failed: `{test_detail[:300]}`"

    range_result = ""
    if selected_range:
        range_result = (
            f"\n*DVR range test:*\n"
            f"🕐 `{range_label}`\n"
            f"✅ Selected segments: `{selected_seconds}s`\n"
        )

    await status_message.edit_text(
        f"📡 *{channel['channel_name']} MPD report*\n\n"
        f"Type: `{info['type']}`\n"
        f"DVR window: `{timeshift}`\n"
        f"Manifest update: `{info['minimum_update'] or 'unknown'}`\n"
        f"Timeline entries: `{info['timeline_count']}`\n"
        f"Available segments: `{info['segment_count']}`\n"
        f"SegmentTemplate: `{'yes' if info['has_segment_template'] else 'no'}`\n\n"
        f"💧 Watermark: `DishTV SMART+ (permanent default)`\n"
        f"{range_result}\n"
        f"*live_start_index test:*\n{option_result}\n\n"
        "Pogo ka source MPEG-DASH MPD hai. "
        "`-live_start_index` HLS/M3U8 ke liye hota hai; "
        "normal `/rec` live edge se record karega. "
        "Past range ke liye `/rec Pogo -t START - END` use karein.",
        parse_mode=ParseMode.MARKDOWN,
    )


async def _auto_delete(bot, chat_id, message_id, delay):
    await asyncio.sleep(delay)
    try:
        await bot.delete_message(chat_id=chat_id, message_id=message_id)
    except Exception:
        pass

async def check_process_slot(update: Update) -> bool:
    """Return True if a processing slot is free, False (after sending busy msg) if all slots taken."""
    global _active_processes
    uid = update.effective_user.id
    target_message = update.effective_message
    if is_owner(uid) or is_admin(uid):
        return True
    if _active_processes >= MAX_PROCESSES:
        await target_message.reply_text(
            f"⚠️ *Server Busy ({_active_processes}/{MAX_PROCESSES} Processes Running)*\n\n"
            "All processing slots are currently in use.\n\n"
            "⏳ Please wait a few minutes and try again.\n\n"
            "💎 Want instant access with higher limits and no waiting?\n"
            f"Upgrade to the Paid Bot.\n\n"
            f"👉 Contact: {PAID_BOT_CONTACT}",
            parse_mode=ParseMode.MARKDOWN
        )
        return False
    return True

# ── Bot commands ───────────────────────────────

async def start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    user = update.effective_user

    # Handle deep link verification: /start verify_<user_id>_<token>
    if context.args and context.args[0].startswith("verify_"):
        parts = context.args[0].split("_", 2)
        if len(parts) == 3:
            _, uid_str, token = parts
            if uid_str == str(user.id):
                if mark_verified(user.id, token):
                    expiry_mins = VERIFICATION_EXPIRY_SECONDS // 60
                    await update.message.reply_text(
                        f"✅ *Verification Successful!*\n\n"
                        f"Access granted for *{expiry_mins} minutes*.\n"
                        f"Ab `/rec` use kar sakte ho.",
                        parse_mode=ParseMode.MARKDOWN
                    )
                else:
                    await update.message.reply_text(
                        "❌ *Verification failed.*\n"
                        "Link expire ho gaya ya invalid hai. Dobara `/verify` karo.",
                        parse_mode=ParseMode.MARKDOWN
                    )
            else:
                await update.message.reply_text("❌ Yeh verify link tumhare liye nahi hai.")
            return

    role = get_user_role(user.id)
    role_icon = {"owner": "👑", "admin": "👨\u200d✈\ufe0f", "user": "👤"}[role]

    text = (
        f"{role_icon} *JioTV+ ReBorn Bot*\n"
        f"Role: `{role.upper()}` | User: `{user.first_name}`\n\n"
        "*Commands:*\n"
        "🎞️ `/Qualitymax` — replied video ki quality convert karo\n"
        "🛡 `/verify` — Access unlock karo (40 min)\n"
        "📼 `/rec <channel> MM:SS` ya `-t HH:MMAM - HH:MMPM`\n"
        "📋 `/channels` — Channels list\n"
        "🔍 `/search <name>` — Channel search\n"
        "ℹ\ufe0f `/myinfo` — Apna info dekho\n"
    )
    if role in ("owner", "admin"):
        text += "📢 `/broadcast <msg>` — Sabko message bhejo\n"
    if role == "owner":
        text += (
            "\n*Owner Commands:*\n"
            "🔑 `/login <mobile>` — Owner DishTV login\n"
            "🔐 `/otp <code>` — Owner OTP verify\n"
            "🔢 `/addadmin <user_id>` — Admin add\n"
            "🗑 `/removeadmin <user_id>` — Admin remove\n"
            "👥 `/adminlist` — Admin list\n"
            "🌐 `/proxy` — Proxy URL (hidden)\n"
            "💾 `/setowner <user_id>` — Owner set\n"
        )
    text += (
        "\n*Example:*\n"
        "`/rec Pogo 01:00` ya `/rec Pogo -t 12:00PM - 01:00PM`"
    )
    await update.message.reply_text(text, parse_mode=ParseMode.MARKDOWN)


async def myinfo(update: Update, context: ContextTypes.DEFAULT_TYPE):
    user = update.effective_user
    role = get_user_role(user.id)
    creds = load_credentials()

    jio_mobile = "❌ Not logged in"
    expiry = "N/A"
    if creds:
        try:
            mobile = creds.get("sessionAttributes", {}).get("user", {}).get("mobile", "")
            name = creds.get("sessionAttributes", {}).get("user", {}).get("commonName", "")
            jio_mobile = f"{name} ({mobile})"
            jwt = creds.get("authToken", "")
            if jwt:
                parts = jwt.split(".")
                if len(parts) > 1:
                    payload = json.loads(base64.b64decode(parts[1] + "=" * (-len(parts[1]) % 4)))
                    exp = payload.get("exp", 0)
                    exp_dt = datetime.fromtimestamp(exp, tz=IST)
                    expiry = exp_dt.strftime("%d-%b-%Y %I:%M %p")
        except Exception:
            pass

    text = (
        f"👤 *User Info*\n"
        f"Name: `{user.first_name}`\n"
        f"ID: `{user.id}`\n"
        f"Role: `{role.upper()}`\n"
        f"Username: @{user.username or 'N/A'}\n\n"
        f"📱 *DishTV Status*\n"
        f"Mobile: `{jio_mobile}`\n"
        f"Token Expiry: `{expiry}`"
    )
    await update.message.reply_text(text, parse_mode=ParseMode.MARKDOWN)


@owner_only
async def login_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not context.args:
        await update.message.reply_text("❌ Usage: `/login <10-digit mobile>`", parse_mode=ParseMode.MARKDOWN)
        return

    mobile = context.args[0].strip()
    if not re.match(r"^\d{10}$", mobile):
        await update.message.reply_text("❌ 10-digit mobile number daliye. Example: `/login 9876543210`", parse_mode=ParseMode.MARKDOWN)
        return

    msg = await update.message.reply_text(f"🔑 *{mobile}* pe OTP bhej rahe hain...", parse_mode=ParseMode.MARKDOWN)

    result = send_jio_otp_api(mobile)

    if result["status"] == "success":
        user_data = get_user_data()
        user_data[str(update.effective_user.id)] = {
            "mobile": mobile,
            "pending": True,
            "login_time": datetime.now(IST).isoformat()
        }
        save_user_data(user_data)
        await msg.edit_text(
            f"✅ OTP *{mobile}* pe bhej diya!\n"
            f"Ab `/otp <6-digit code>` se verify karo.",
            parse_mode=ParseMode.MARKDOWN
        )
    else:
        await msg.edit_text(f"❌ OTP fail: {result['message']}")


@owner_only
async def otp_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not context.args:
        await update.message.reply_text("❌ Usage: `/otp <6-digit code>`", parse_mode=ParseMode.MARKDOWN)
        return

    otp = context.args[0].strip()
    if not re.match(r"^\d{6}$", otp):
        await update.message.reply_text("❌ 6-digit OTP daliye. Example: `/otp 123456`", parse_mode=ParseMode.MARKDOWN)
        return

    user_data = get_user_data()
    user_entry = user_data.get(str(update.effective_user.id))
    if not user_entry or not user_entry.get("pending"):
        await update.message.reply_text("❌ Pehle `/login <mobile>` se OTP request karo.", parse_mode=ParseMode.MARKDOWN)
        return

    mobile = user_entry["mobile"]
    msg = await update.message.reply_text("🔐 OTP verify ho raha hai...")

    result = verify_jio_otp_api(mobile, otp)

    if result["status"] == "success":
        user_entry["pending"] = False
        user_entry["verified"] = True
        user_entry.pop("login_time", None)
        save_user_data(user_data)
        await msg.edit_text("✅ *JioTV Login Successful!*\nAb `/live` ya `/rec` commands use kar sakte ho.", parse_mode=ParseMode.MARKDOWN)
        # Remove the OTP command from the chat when Telegram allows deletion.
        try:
            await update.message.delete()
        except Exception:
            pass
    else:
        await msg.edit_text(f"❌ Verify fail: {result['message']}\nDobara try karo: `/otp <code>`", parse_mode=ParseMode.MARKDOWN)


def _quality_source_from_message(message):
    """Return Telegram file metadata for a replied video or video document."""
    if not message:
        return None
    if message.video:
        return {
            "file_id": message.video.file_id,
            "file_name": message.video.file_name or "video.mp4",
            "file_size": message.video.file_size or 0,
        }
    if message.document:
        mime = (message.document.mime_type or "").lower()
        name = message.document.file_name or "video.mp4"
        if mime.startswith("video/") or name.lower().endswith(
            (".mp4", ".mkv", ".mov", ".webm", ".avi", ".ts")
        ):
            return {
                "file_id": message.document.file_id,
                "file_name": name,
                "file_size": message.document.file_size or 0,
            }
    return None


async def qualitymax_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show output-quality buttons for a replied Telegram video."""
    now = time.time()
    for token, item in list(QUALITY_PENDING.items()):
        if now - item.get("created_at", 0) > QUALITY_PENDING_TTL:
            QUALITY_PENDING.pop(token, None)
    source = _quality_source_from_message(update.message.reply_to_message)
    if not source:
        await update.message.reply_text(
            "❌ `/Qualitymax` ko kisi video ya video-document ke reply mein bhejo.",
            parse_mode=ParseMode.MARKDOWN,
        )
        return

    if source["file_size"] and source["file_size"] > TELEGRAM_BOT_DOWNLOAD_LIMIT:
        size_mb = source["file_size"] / (1024 * 1024)
        await update.message.reply_text(
            f"❌ Source video {size_mb:.1f} MB hai.\n\n"
            f"Is Telegram Bot API setup mein {telegram_limit_text()} se badi files download nahi ho sakti.\n"
            f"Video ko {telegram_limit_text()} se chhota karke dobara bhejo, "
            "phir `/Qualitymax` reply mein use karo.",
        )
        return

    token = _secrets.token_hex(6)
    QUALITY_PENDING[token] = {
        "user_id": update.effective_user.id,
        "chat_id": update.effective_chat.id,
        "file_id": source["file_id"],
        "file_name": source["file_name"],
        "created_at": time.time(),
    }
    keyboard = [
        [
            InlineKeyboardButton("140p", callback_data=f"qualitymax:{token}:140"),
            InlineKeyboardButton("240p", callback_data=f"qualitymax:{token}:240"),
            InlineKeyboardButton("480p", callback_data=f"qualitymax:{token}:480"),
        ],
        [
            InlineKeyboardButton("720p", callback_data=f"qualitymax:{token}:720"),
            InlineKeyboardButton("1080p", callback_data=f"qualitymax:{token}:1080"),
        ],
    ]
    await update.message.reply_text(
        "🎞️ *Output quality select karo:*\n"
        f"`{source['file_name']}`\n\n"
        "Video ko selected quality mein convert karke Telegram par upload kiya jayega.",
        reply_markup=InlineKeyboardMarkup(keyboard),
        parse_mode=ParseMode.MARKDOWN,
    )


async def _transcode_video(input_path: str, output_path: str, height: int):
    """Transcode a Telegram video to a normalized H.264/AAC MP4."""
    cmd = [
        "ffmpeg", "-hide_banner", "-y",
        "-i", input_path,
        "-map", "0:v:0",
        "-map", "0:a?",
        "-vf", f"scale=-2:{height}",
        "-c:v", "libx264",
        "-crf", "23",
        "-preset", "ultrafast",
        "-pix_fmt", "yuv420p",
        "-c:a", "aac",
        "-b:a", "128k",
        "-ar", "48000",
        "-ac", "2",
        "-disposition:a:0", "default",
        "-movflags", "+faststart",
        output_path,
    ]
    proc = await asyncio.create_subprocess_exec(
        *cmd,
        stdout=asyncio.subprocess.DEVNULL,
        stderr=asyncio.subprocess.PIPE,
    )
    try:
        _, stderr = await asyncio.wait_for(proc.communicate(), timeout=1800)
    except asyncio.TimeoutError:
        proc.kill()
        await proc.wait()
        return False, "Conversion timed out."
    if proc.returncode != 0:
        return False, stderr.decode(errors="replace")[-1200:]
    return True, ""


async def qualitymax_callback(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    parts = query.data.split(":")
    if len(parts) != 3:
        await query.answer("Invalid quality request.", show_alert=True)
        return
    token, height_text = parts[1], parts[2]
    try:
        height = int(height_text)
    except ValueError:
        await query.answer("Invalid quality.", show_alert=True)
        return
    if height not in (140, 240, 480, 720, 1080):
        await query.answer("Unsupported quality.", show_alert=True)
        return

    pending = QUALITY_PENDING.get(token)
    if not pending or time.time() - pending.get("created_at", 0) > QUALITY_PENDING_TTL:
        QUALITY_PENDING.pop(token, None)
        await query.answer("Yeh quality selection expire ho chuki hai.", show_alert=True)
        return
    if pending["user_id"] != query.from_user.id:
        await query.answer("Yeh button jis user ne banaya tha, sirf wahi use kar sakta hai.", show_alert=True)
        return
    if not await check_process_slot(update):
        return
    QUALITY_PENDING.pop(token, None)

    await query.answer(f"{height}p conversion start ho rahi hai...")
    work_dir = f"/tmp/qualitymax_{_secrets.token_hex(8)}"
    os.makedirs(work_dir, exist_ok=True)
    input_path = os.path.join(work_dir, "source")
    output_path = os.path.join(work_dir, f"converted_{height}p.mp4")
    status_message = query.message
    global _active_processes
    _active_processes += 1
    try:
        await status_message.edit_text(
            f"⬇️ Video download ho raha hai...\n🎞️ Quality: *{height}p*",
            parse_mode=ParseMode.MARKDOWN,
        )
        try:
            telegram_file = await context.bot.get_file(pending["file_id"])
            await telegram_file.download_to_drive(custom_path=input_path)
        except Exception as exc:
            error_text = str(exc)
            if "file is too big" in error_text.lower():
                await status_message.edit_text(
                    f"❌ Source video is Telegram Bot API ki {telegram_limit_text()} "
                    "download limit se badi hai.\n\n"
                    "Video ko pehle compress/short karke dobara bhejo.",
                )
            else:
                await status_message.edit_text(
                    f"❌ Source video download nahi ho saka:\n`{error_text[:800]}`",
                    parse_mode=ParseMode.MARKDOWN,
                )
            return
        await status_message.edit_text(
            f"⚙️ Video *{height}p* mein convert ho raha hai...",
            parse_mode=ParseMode.MARKDOWN,
        )
        ok, error = await _transcode_video(input_path, output_path, height)
        if not ok:
            await status_message.edit_text(
                f"❌ Conversion fail ho gaya.\n\n```{error[-1000:]}```",
                parse_mode=ParseMode.MARKDOWN,
            )
            return
        valid, validation_error = await validate_recording_file(output_path)
        if not valid:
            await status_message.edit_text(
                f"❌ Converted video corrupt hai; upload roka gaya.\n\n"
                f"```{validation_error[-1000:]}```",
                parse_mode=ParseMode.MARKDOWN,
            )
            return

        size_mb = os.path.getsize(output_path) / (1024 * 1024)
        if os.path.getsize(output_path) > TELEGRAM_BOT_UPLOAD_LIMIT:
            await status_message.edit_text(
                f"❌ Converted `{height}p` file {size_mb:.1f} MB hai.\n\n"
                f"Telegram Bot API upload limit {telegram_upload_limit_text()} hai. "
                "Is video ke liye lower quality choose karo.",
                parse_mode=ParseMode.MARKDOWN,
            )
            return
        await status_message.edit_text(
            f"📤 *{height}p video upload ho raha hai...* ({size_mb:.1f} MB)",
            parse_mode=ParseMode.MARKDOWN,
        )
        caption = f"🎞️ Converted Quality: *{height}p*\n📄 `{pending['file_name']}`"
        try:
            with open(output_path, "rb") as video_file:
                await context.bot.send_video(
                    chat_id=pending["chat_id"],
                    video=video_file,
                    caption=caption,
                    parse_mode=ParseMode.MARKDOWN,
                    supports_streaming=True,
                    read_timeout=600,
                    write_timeout=600,
                )
        except Exception:
            with open(output_path, "rb") as document_file:
                await context.bot.send_document(
                    chat_id=pending["chat_id"],
                    document=document_file,
                    caption=caption,
                    parse_mode=ParseMode.MARKDOWN,
                    read_timeout=600,
                    write_timeout=600,
                )
        await status_message.delete()
    except Exception as exc:
        logger.exception("Qualitymax conversion failed")
        try:
            await status_message.edit_text(f"❌ Quality conversion fail: `{str(exc)[:800]}`")
        except Exception:
            pass
    finally:
        _active_processes -= 1
        shutil.rmtree(work_dir, ignore_errors=True)


async def verify_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    user = update.effective_user

    # Owner/admin/premium users don't need verification.
    if is_owner(user.id) or is_admin(user.id) or is_premium(user.id):
        await update.message.reply_text(
            "✅ Owner/Premium/Admin ko verification ki zaroorat nahi hai."
        )
        return

    # Already verified?
    if is_verified(user.id):
        tokens = get_verify_tokens()
        entry = tokens.get(str(user.id), {})
        verified_at = entry.get("verified_at")
        if verified_at:
            elapsed = (datetime.now(IST) - datetime.fromisoformat(verified_at)).total_seconds()
            remaining = int((VERIFICATION_EXPIRY_SECONDS - elapsed) / 60)
            await update.message.reply_text(
                f"✅ *Tum already verified ho!*\n"
                f"⏳ Access bacha hai: *{remaining} minutes*",
                parse_mode=ParseMode.MARKDOWN
            )
            return

    token = generate_verify_token(user.id)
    bot_username = BOTUSERNAME or context.bot.username
    deep_link = f"https://t.me/{bot_username}?start=verify_{user.id}_{token}"
    short_link = shorten_url(deep_link)

    keyboard = InlineKeyboardMarkup([
        [InlineKeyboardButton("✅ Verify", url=short_link)],
        [InlineKeyboardButton("❓ How to Verify", callback_data="howto_verify")],
    ])
    msg = await update.message.reply_text(
        "🔐 *Verification Required*\n\n"
        "Click the Verify button below to unlock access for 40 minutes.\n\n"
        "⚠️ This verification message will be automatically deleted after 10 minutes.",
        reply_markup=keyboard,
        parse_mode=ParseMode.MARKDOWN
    )
    asyncio.create_task(_auto_delete(context.bot, update.effective_chat.id, msg.message_id, 600))


async def howto_verify_callback(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    await query.answer()
    await query.message.reply_text(
        "❓ *Verification Kaise Kare?*\n\n"
        "1️⃣ `/verify` command bhejo\n"
        "2️⃣ *✅ Verify* button dabao\n"
        "3️⃣ Jo page khule uspe ad skip karo ya task complete karo\n"
        "4️⃣ Last mein bot ka link aayega — usse open karo\n"
        "5️⃣ Bot bolega *Verification Successful!*\n\n"
        f"✅ Iske baad *{VERIFICATION_EXPIRY_SECONDS // 60} minute* tak access milega.\n\n"
        f"📌 Group: {GROUP_LINK}" if GROUP_LINK else
        "❓ *Verification Kaise Kare?*\n\n"
        "1️⃣ `/verify` command bhejo\n"
        "2️⃣ *✅ Verify* button dabao\n"
        "3️⃣ Jo page khule uspe ad skip karo ya task complete karo\n"
        "4️⃣ Last mein bot ka link aayega — usse open karo\n"
        "5️⃣ Bot bolega *Verification Successful!*\n\n"
        f"✅ Iske baad *{VERIFICATION_EXPIRY_SECONDS // 60} minute* tak access milega.",
        parse_mode=ParseMode.MARKDOWN
    )


def _fetch_cenc_key(stream_url: str, license_url: str, cookie: str, user_agent: str) -> str:
    """Fetch the ClearKey decryption key for a CENC-encrypted DASH stream.
    Returns key_hex string, or empty string on failure."""
    try:
        import base64 as _b64
        padding = lambda s: s + "=" * (-len(s) % 4)
        hdrs = {}
        if cookie:
            hdrs["Cookie"] = cookie
        if user_agent:
            hdrs["User-Agent"] = user_agent
        mpd = requests.get(stream_url, headers=hdrs, timeout=10).text
        kid_match = re.search(r'default_KID="([^"]+)"', mpd)
        if not kid_match:
            return ""
        kid_uuid = kid_match.group(1).replace("-", "")
        kid_bytes = bytes.fromhex(kid_uuid)
        kid_b64 = _b64.urlsafe_b64encode(kid_bytes).rstrip(b"=").decode()
        lic = requests.post(
            license_url,
            data=json.dumps({"kids": [kid_b64], "type": "temporary"}),
            headers={"Content-Type": "application/json"},
            timeout=5,
        ).json()
        key_b64 = lic["keys"][0]["k"]
        return _b64.urlsafe_b64decode(padding(key_b64)).hex()
    except Exception:
        return ""


# ── Progress helpers ──────────────────────────

def _read_ffmpeg_progress(progress_file: str) -> dict:
    """Read FFmpeg -progress file and return latest key=value pairs."""
    if not os.path.exists(progress_file):
        return {}
    try:
        with open(progress_file, "r") as f:
            data = {}
            for line in f:
                line = line.strip()
                if "=" in line:
                    k, _, v = line.partition("=")
                    data[k.strip()] = v.strip()
        return data
    except Exception:
        return {}


def _progress_int(value, default: int = 0) -> int:
    """Parse FFmpeg progress numbers; fields can legally be reported as N/A."""
    try:
        return int(str(value).strip())
    except (TypeError, ValueError):
        return default


def _progress_bar(pct: int, width: int = 13) -> str:
    filled = int(width * pct / 100)
    return "■" * filled + "□" * (width - filled)

def _fmt_time(seconds: float) -> str:
    h = int(seconds // 3600)
    m = int((seconds % 3600) // 60)
    s = int(seconds % 60)
    return f"{h:02d}:{m:02d}:{s:02d}"

def _build_progress_msg(filename: str, pct: int, elapsed: float,
                        speed_mbps: float, channel: dict,
                        user, cancel_id: str, total_duration: float = 0,
                        status: str = "Downloading") -> str:
    bar = _progress_bar(pct)
    username = f"@{user.username}" if user.username else user.first_name
    platform = channel.get("channelCategoryId", "Unknown")
    total_duration = max(0, float(total_duration))
    recorded = min(max(0, float(elapsed)), total_duration) if total_duration else max(0, float(elapsed))
    remaining = max(0, total_duration - recorded) if total_duration else 0
    time_line = (
        f"*Recorded:* `{_fmt_time(recorded)} / {_fmt_time(total_duration)}`\n"
        f"*Remaining:* `{_fmt_time(remaining)}`\n"
        if total_duration else
        f"*Elapsed:* `{_fmt_time(recorded)}`\n"
    )
    return (
        f"📄 *File:*\n`{filename}`\n\n"
        f"*Progress:*\n"
        f"`[{bar}] {pct}%`\n\n"
        f"*Status:* {status}\n"
        f"{time_line}"
        f"*Speed:* `{speed_mbps:.2f} MB/s`\n\n"
        f"*Platform:* {platform}\n"
        f"*User:* {username}\n"
        f"*User ID:* `{user.id}`\n\n"
        f"❌ *Cancel Command:*\n`/cancel {cancel_id}`"
    )


async def probe_audio_tracks(stream_url: str, cookie: str = "",
                            user_agent: str = "") -> list:
    """Probe audio streams and return their ordinal index plus readable labels."""
    cmd = ["ffprobe", "-v", "error", "-select_streams", "a",
           "-show_entries", "stream_tags=language,title",
           "-of", "json"]
    if cookie or user_agent:
        headers = ""
        if cookie:
            headers += f"Cookie: {cookie}\r\n"
        if user_agent:
            headers += f"User-Agent: {user_agent}\r\n"
        cmd += ["-headers", headers]
    if user_agent:
        cmd += ["-user_agent", user_agent]
    if cookie:
        cmd += ["-cookies", cookie]
    cmd += [stream_url]
    try:
        proc = await asyncio.create_subprocess_exec(
            *cmd, stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.PIPE
        )
        stdout, _ = await asyncio.wait_for(proc.communicate(), timeout=25)
        if proc.returncode != 0:
            return []
        streams = json.loads(stdout.decode(errors="replace")).get("streams", [])
    except (asyncio.TimeoutError, json.JSONDecodeError, OSError):
        return []

    tracks = []
    for ordinal, stream in enumerate(streams):
        tags = stream.get("tags") or {}
        language = str(tags.get("language", "")).lower()
        title = str(tags.get("title", "")).strip()
        text = f"{language} {title}".lower()
        name = next(
            (label for key, label in (
                ("hin", "Hindi"), ("hindi", "Hindi"),
                ("hi", "Hindi"),
                ("tam", "Tamil"), ("tamil", "Tamil"),
                ("ta", "Tamil"),
                ("tel", "Telugu"), ("telugu", "Telugu"),
                ("te", "Telugu"),
                ("kan", "Kannada"), ("kannada", "Kannada"),
                ("kn", "Kannada"),
                ("mal", "Malayalam"), ("ml", "Malayalam"),
                ("mar", "Marathi"), ("mr", "Marathi"),
                ("eng", "English"), ("english", "English"),
                ("en", "English"),
                ("ori", "Odia"), ("odia", "Odia"),
                ("or", "Odia"),
            ) if key in text),
            title or language.upper() or f"Audio {ordinal + 1}",
        )
        language_code = next(
            (
                code for code, label in (
                    ("hin", "Hindi"), ("tam", "Tamil"), ("tel", "Telugu"),
                    ("kan", "Kannada"), ("mal", "Malayalam"),
                    ("mar", "Marathi"), ("eng", "English"), ("ori", "Odia"),
                )
                if label.lower() == name.lower()
            ),
            language if len(language) in (2, 3) else "",
        )
        tracks.append({
            "index": ordinal,
            "name": name,
            "language_code": language_code,
        })
    return tracks


def _audio_statuses(tracks):
    """Build the requested language status line from ffprobe results."""
    names = {track["name"].lower() for track in tracks}
    return " ".join(
        f"{language} {'✅' if language.lower() in names else '❎'}"
        for language in (
            "Hindi", "Tamil", "Telugu", "Malayalam", "Kannada",
            "Marathi", "English", "Odia",
        )
    )


def _audio_index_for_language(tracks, language):
    language = language.lower()
    for track in tracks:
        if track["name"].lower() == language:
            return track["index"]
    return tracks[0]["index"] if tracks else 0


def _audio_options(audio_mode: str, audio_index: int,
                   audio_tracks: list | None = None) -> list:
    """Return FFmpeg audio maps plus readable metadata for each mapped track."""
    if audio_mode != "multi" or not audio_tracks:
        return [
            "-map", f"0:a:{max(0, int(audio_index))}?",
            "-disposition:a:0", "default",
        ]

    options = []
    for output_index, track in enumerate(audio_tracks):
        source_index = max(0, int(track.get("index", output_index)))
        options += ["-map", f"0:a:{source_index}?"]
        title = str(track.get("name") or f"Audio {output_index + 1}")
        options += [
            f"-metadata:s:a:{output_index}", f"title={title}",
            f"-metadata:s:a:{output_index}", f"handler_name={title}",
        ]
        language_code = str(track.get("language_code") or "").lower()
        if language_code:
            options += [
                f"-metadata:s:a:{output_index}", f"language={language_code}",
            ]
        options += [
            f"-disposition:a:{output_index}",
            "default" if output_index == 0 else "0",
        ]
    return options


def _recording_bitrates(duration_seconds: int, audio_mode: str,
                        audio_tracks: list | None = None) -> tuple[str, str]:
    """Choose duration-aware bitrates for 576p multi-audio recordings."""
    track_count = (
        len(audio_tracks) if audio_mode == "multi" and audio_tracks
        else 1
    )
    audio_bitrate = 64_000
    # Keep room for MP4 overhead and bitrate variance instead of spending the
    # entire file-size limit on nominal media bitrate.
    # Keep bitrate proportional to the requested duration while retaining
    # good 576p quality. The Telegram/local Bot API limit is enforced by the
    # upload client, not by an arbitrary 500 MB application cutoff.
    budget_bps = 2_800_000
    reserved_audio_bps = track_count * audio_bitrate
    video_bps = int(budget_bps - reserved_audio_bps)
    video_bps = max(350_000, min(2_500_000, video_bps))
    return f"{video_bps // 1000}k", f"{audio_bitrate // 1000}k"


async def _edit_callback_message(query, text, **kwargs):
    """Edit a callback message without logging harmless no-op edit errors."""
    try:
        await query.edit_message_text(text, **kwargs)
    except Exception as exc:
        if "Message is not modified" not in str(exc):
            raise


async def start_recording(stream_url: str, duration_seconds: int, output_path: str,
                          cancel_id: str, cookie: str = "", user_agent: str = "",
                          license_url: str = "", quality: str = "1080p",
                          aspect: str = "16:9", audio_index: int = 0,
                          audio_mode: str = DEFAULT_AUDIO_MODE,
                          audio_tracks: list | None = None,
                          key_stream_url: str = ""):
    """Start FFmpeg as a non-blocking subprocess. Returns (proc, progress_file)."""
    progress_file = f"/tmp/ffmpeg_prog_{cancel_id}.txt"
    # Live feeds can contain incomplete segments or temporarily corrupt packets.
    # FFmpeg must fail promptly; the outer recording job handles one fresh
    # signed-stream retry instead of reconnecting inside this process.
    live_input_options = [
        "-fflags", "+discardcorrupt+genpts",
        "-analyzeduration", "10M",
        "-probesize", "10M",
        "-thread_queue_size", "4096",
        # Do not let a stalled CDN segment hold a short recording for minutes.
        "-rw_timeout", "8000000",
    ]
    cmd = ["ffmpeg", "-hide_banner", "-y"]
    if cookie or user_agent:
        header_str = ""
        if cookie:
            header_str += f"Cookie: {cookie}\r\n"
        if user_agent:
            header_str += f"User-Agent: {user_agent}\r\n"
        cmd += ["-headers", header_str]
    if user_agent:
        cmd += ["-user_agent", user_agent]
    if cookie:
        cmd += ["-cookies", cookie]
    if license_url:
        key_hex = await asyncio.get_event_loop().run_in_executor(
            None, _fetch_cenc_key, key_stream_url or stream_url,
            license_url, cookie, user_agent
        )
        if key_hex:
            cmd += ["-cenc_decryption_key", key_hex]

    input_options = list(live_input_options)
    if os.path.isfile(stream_url):
        # A trimmed local MPD still references the signed HTTPS media
        # segments through BaseURL. Allow both the local manifest and its
        # remote DASH children.
        cmd += [
            "-protocol_whitelist",
            "file,https,tcp,tls,crypto,data",
        ]
    else:
        input_options = live_input_options

    watermark_input = ""
    if WATERMARK_URL:
        watermark_input = await asyncio.get_running_loop().run_in_executor(
            None, _get_watermark_input
        )

    # Recording quality is fixed at 576p.
    height = 576
    video_bitrate, audio_bitrate = _recording_bitrates(
        duration_seconds, audio_mode, audio_tracks
    )
    if watermark_input:
        watermark_mode, watermark_offset = get_watermark_position()
        if watermark_mode == "right":
            watermark_x = f"main_w-overlay_w-{watermark_offset}"
        else:
            watermark_x = str(watermark_offset)
        if aspect == "4:6":
            base_filter = (
                f"[0:v:0]crop=ih*2/3:ih:(iw-ih*2/3)/2:0,"
                f"scale=-2:{height}[base]"
            )
        else:
            base_filter = f"[0:v:0]scale=-2:{height}[base]"
        audio_options = _audio_options(audio_mode, audio_index, audio_tracks)
        cmd += [
            *input_options,
            "-i", stream_url,
            "-loop", "1",
            "-i", watermark_input,
            "-t", str(duration_seconds),
            "-filter_complex",
            f"{base_filter};[1:v]scale=100:-1[watermark];"
            f"[base][watermark]overlay={watermark_x}:main_h-overlay_h-20[outv]",
            "-map", "[outv]",
            *audio_options,
            "-c:v", "libx264", "-b:v", video_bitrate,
            "-maxrate", video_bitrate, "-bufsize", f"{int(video_bitrate[:-1]) * 2}k",
            "-preset", "veryfast",
            "-pix_fmt", "yuv420p",
            "-fps_mode", "cfr", "-r", "25",
            "-profile:v", "high", "-level:v", "4.1",
            "-c:a", "aac",
            "-b:a", audio_bitrate,
            "-ar", "48000", "-ac", "2",
            "-avoid_negative_ts", "make_zero",
            "-max_muxing_queue_size", "4096",
            "-movflags", "+faststart+use_metadata_tags",
            "-progress", progress_file,
            output_path,
        ]
    else:
        audio_options = _audio_options(audio_mode, audio_index, audio_tracks)
        video_filter = (
            f"crop=ih*2/3:ih:(iw-ih*2/3)/2:0,scale=-2:{height}"
            if aspect == "4:6" else f"scale=-2:{height}"
        )
        cmd += [
            *input_options,
            "-i", stream_url,
            "-t", str(duration_seconds),
            "-map", "0:v:0",
            *audio_options,
            "-vf", video_filter,
            "-c:v", "libx264", "-b:v", video_bitrate,
            "-maxrate", video_bitrate, "-bufsize", f"{int(video_bitrate[:-1]) * 2}k",
            "-preset", "veryfast",
            "-pix_fmt", "yuv420p",
            "-fps_mode", "cfr", "-r", "25",
            "-profile:v", "high", "-level:v", "4.1",
            "-c:a", "aac",
            "-b:a", audio_bitrate,
            "-ar", "48000", "-ac", "2",
            "-avoid_negative_ts", "make_zero",
            "-max_muxing_queue_size", "4096",
            "-movflags", "+faststart+use_metadata_tags",
            "-progress", progress_file,
            output_path,
        ]

    proc = await asyncio.create_subprocess_exec(
        *cmd,
        stdout=asyncio.subprocess.DEVNULL,
        stderr=asyncio.subprocess.PIPE,
    )
    return proc, progress_file


async def validate_recording_file(path: str) -> tuple[bool, str]:
    """Decode the complete output before upload so broken MP4s never reach Telegram."""
    if not os.path.exists(path) or os.path.getsize(path) < 1024:
        return False, "Output file missing or empty."
    cmd = [
        "ffmpeg", "-hide_banner", "-v", "error", "-xerror",
        "-i", path,
        "-map", "0:v:0", "-map", "0:a:0?",
        "-f", "null", "-",
    ]
    try:
        proc = await asyncio.create_subprocess_exec(
            *cmd, stdout=asyncio.subprocess.DEVNULL,
            stderr=asyncio.subprocess.PIPE,
        )
        _, stderr = await asyncio.wait_for(proc.communicate(), timeout=180)
        if proc.returncode == 0:
            return True, ""
        return False, stderr.decode(errors="replace")[-1200:]
    except asyncio.TimeoutError:
        proc.kill()
        await proc.wait()
        return False, "Output validation timed out."
    except OSError as exc:
        return False, str(exc)


async def _run_recording_attempt(update, context, channel, duration_seconds,
                                 quality, aspect, audio_index, audio_mode,
                                 audio_tracks, msg,
                                 out_file, cancel_id):
    """Run one guarded FFmpeg attempt and return status, stderr, and media time."""
    proc = None
    progress_file = None
    stderr_task = None
    try:
        proc, progress_file = await start_recording(
            channel["stream_url"], duration_seconds, out_file, cancel_id,
            cookie=channel.get("cookie", ""),
            user_agent=channel.get("user_agent", ""),
            license_url=channel.get("license_key", ""),
            quality=quality, aspect=aspect, audio_index=audio_index,
            audio_mode=audio_mode,
            audio_tracks=audio_tracks,
            key_stream_url=channel.get("key_stream_url", ""),
        )
        ACTIVE_RECORDINGS[cancel_id] = proc
        stderr_task = asyncio.create_task(proc.stderr.read())
        user_obj = update.effective_user
        filename = os.path.basename(out_file)
        try:
            await msg.edit_text(
                _build_progress_msg(
                    filename, 0, 0.0, 0.0, channel, user_obj, cancel_id,
                    total_duration=duration_seconds,
                ),
                parse_mode=ParseMode.MARKDOWN,
            )
        except Exception:
            pass

        rec_start = time.time()
        # Encoding can be slower than real time on a busy worker. Use a
        # generous hard ceiling, but stop promptly when neither media time nor
        # the output file advances.
        wall_deadline = rec_start + max(
            60, duration_seconds * 4 + RECORDING_TIMEOUT_GRACE_SECONDS
        )
        cancelled = False
        stalled = False
        stall_reason = ""
        media_elapsed = 0.0
        last_activity_time = rec_start
        last_progress_us = 0
        last_output_size = 0
        while True:
            remaining_wall_time = wall_deadline - time.time()
            if remaining_wall_time <= 0:
                stalled = True
                stall_reason = "recording exceeded its maximum processing time"
                try:
                    if proc.returncode is None:
                        proc.kill()
                        await proc.wait()
                except ProcessLookupError:
                    pass
                break
            try:
                await asyncio.wait_for(
                    asyncio.shield(proc.wait()),
                    timeout=min(5.0, remaining_wall_time),
                )
                break
            except asyncio.TimeoutError:
                pass
            if cancel_id not in ACTIVE_RECORDINGS:
                cancelled = True
                break
            wall_elapsed = time.time() - rec_start
            pg = _read_ffmpeg_progress(progress_file)
            out_us = _progress_int(pg.get("out_time_us"), 0)
            media_elapsed = out_us / 1_000_000 if out_us > 0 else wall_elapsed
            media_elapsed = min(media_elapsed, duration_seconds)
            pct = min(99, int(media_elapsed / max(duration_seconds, 1) * 100))
            total_bytes = _progress_int(pg.get("total_size"), 0)
            speed_mbps = (total_bytes / 1024 / 1024) / max(wall_elapsed, 1)
            output_size = (
                os.path.getsize(out_file) if os.path.exists(out_file) else 0
            )
            if out_us > last_progress_us or output_size > last_output_size:
                last_activity_time = time.time()
                last_progress_us = max(last_progress_us, out_us)
                last_output_size = max(last_output_size, output_size)
            if time.time() - last_activity_time >= RECORDING_STALL_TIMEOUT_SECONDS:
                stalled = True
                stall_reason = (
                    f"no media or output progress for "
                    f"{RECORDING_STALL_TIMEOUT_SECONDS} seconds"
                )
                try:
                    if proc.returncode is None:
                        proc.kill()
                        await proc.wait()
                except ProcessLookupError:
                    pass
                break
            try:
                await msg.edit_text(
                    _build_progress_msg(
                        filename, pct, media_elapsed, speed_mbps, channel,
                        user_obj, cancel_id, total_duration=duration_seconds,
                    ),
                    parse_mode=ParseMode.MARKDOWN,
                )
            except Exception:
                pass

        stderr_bytes = await stderr_task
        if cancelled:
            return "cancelled", "", media_elapsed
        if stalled:
            return (
                "timeout",
                f"Stream stopped: {stall_reason} "
                f"(media reached {_fmt_time(media_elapsed)}).",
                media_elapsed,
            )
        if proc.returncode != 0:
            return "failed", stderr_bytes.decode(errors="replace")[-1200:], media_elapsed
        valid, validation_error = await validate_recording_file(out_file)
        if not valid:
            return "invalid", validation_error, media_elapsed
        return "ok", "", media_elapsed
    except Exception as exc:
        # Never leave a failed FFmpeg process running while the outer retry
        # starts another attempt.
        if proc and proc.returncode is None:
            try:
                proc.kill()
                await proc.wait()
            except (ProcessLookupError, OSError):
                pass
        if stderr_task and not stderr_task.done():
            stderr_task.cancel()
        return "failed", str(exc), 0.0
    finally:
        ACTIVE_RECORDINGS.pop(cancel_id, None)
        if progress_file:
            try:
                os.remove(progress_file)
            except OSError:
                pass


@require_verification
async def rec_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    full_text = " ".join(context.args)
    past_range = None

    # Format 1: /rec <channel> HH:MM:SS  or  MM:SS  (duration-based)
    duration_match = re.match(
        r"^(.+?)\s+(\d{1,2}:\d{2}:\d{2}|\d{1,2}:\d{2})$",
        full_text.strip()
    )
    # Format 2: /rec <channel> -t HH:MMAM - HH:MMPM  (time-range-based)
    timerange_match = re.match(
        r"^(.+?)\s+-t\s+(\d{1,2}:\d{2}\s*[APap][Mm])\s*-\s*(\d{1,2}:\d{2}\s*[APap][Mm])$",
        full_text.strip()
    )

    if duration_match:
        channel_name = duration_match.group(1).strip()
        dur_str_raw = duration_match.group(2).strip()
        parts = dur_str_raw.split(":")
        if len(parts) == 3:
            duration_seconds = int(parts[0]) * 3600 + int(parts[1]) * 60 + int(parts[2])
        else:
            duration_seconds = int(parts[0]) * 60 + int(parts[1])
        time_range_label = dur_str_raw
    elif timerange_match:
        channel_name = timerange_match.group(1).strip()
        start_time_str = timerange_match.group(2).strip()
        end_time_str = timerange_match.group(3).strip()
        start_h, start_m = parse_time(start_time_str)
        end_h, end_m = parse_time(end_time_str)
        if start_h is None or end_h is None:
            await update.message.reply_text("❌ Time format sahi nahi. Example: `12:00PM`", parse_mode=ParseMode.MARKDOWN)
            return
        start_total = start_h * 60 + start_m
        end_total = end_h * 60 + end_m
        if end_total < start_total:
            end_total += 24 * 60
        duration_seconds = (end_total - start_total) * 60
        time_range_label = f"{start_time_str} - {end_time_str}"
        past_range = (start_h, start_m, end_h, end_m)
    else:
        await update.message.reply_text(
            "❌ *Format sahi nahi hai.*\n\n"
            "*Option 1* — Duration:\n`/rec <channel> MM:SS`\n`/rec <channel> HH:MM:SS`\n\n"
            "Example: `/rec Pogo 00:30` _(30 sec)_\n"
            "Example: `/rec Pogo 01:30:00` _(1.5 hrs)_\n\n"
            "*Option 2* — Time range:\n`/rec <channel> -t HH:MMAM - HH:MMPM`\n\n"
            "Example: `/rec Pogo -t 12:00PM - 01:00PM`",
            parse_mode=ParseMode.MARKDOWN
        )
        return

    limit_mins = REC_LIMIT_SECONDS // 60
    uid = update.effective_user.id
    unlimited_duration = is_owner(uid) or is_premium(uid)
    if duration_seconds > REC_LIMIT_SECONDS and not unlimited_duration:
        await update.message.reply_text(
            f"❌ *Recording limit exceeded!*\n\n"
            f"Maximum: *{limit_mins} minutes*\n"
            f"Requested: *{duration_seconds // 60} min {duration_seconds % 60} sec*\n\n"
            f"50 minutes ya usse kam ka time range use karo.",
            parse_mode=ParseMode.MARKDOWN
        )
        return

    if not await check_process_slot(update):
        return

    channel = find_channel(channel_name)
    if not channel:
        await update.message.reply_text(
            f"❌ Channel *{channel_name}* nahi mila.\n`/search {channel_name}` try karo.",
            parse_mode=ParseMode.MARKDOWN,
        )
        return
    if not channel.get("stream_url"):
        await update.message.reply_text(
            f"❌ *{channel['channel_name']}* ka stream URL nahi mila.",
            parse_mode=ParseMode.MARKDOWN,
        )
        return

    # Aspect selection is intentionally removed from the recording flow.
    # Recordings use the default 16:9 layout without an extra menu/message.
    prep_message = await update.message.reply_text(
        "🔍 Stream probe ho raha hai…\n"
        "📺 Aspect: *16:9* | Quality: *576p*",
        parse_mode=ParseMode.MARKDOWN,
    )
    channel = refresh_channel(channel)
    pending_stream_url = channel.get("stream_url", "")
    tracks = await probe_audio_tracks(
        pending_stream_url, channel.get("cookie", ""), channel.get("user_agent", "")
    )
    selection_id = _secrets.token_hex(6)
    PENDING_RECORDINGS[selection_id] = {
        "user_id": update.effective_user.id,
        "channel": channel,
        "duration_seconds": duration_seconds,
        "time_range_label": time_range_label,
        "stream_url": pending_stream_url,
        "aspect": "16:9",
        "quality": "576p",
        "tracks": tracks,
        "past_range": past_range,
    }
    status = _audio_statuses(tracks)
    keyboard = [[
        InlineKeyboardButton(
            "✅ Use All Audio Tracks",
            callback_data=f"rec_audio:{selection_id}:multi",
        )
    ]]
    await prep_message.edit_text(
        "📺 *Pogo recording ready*\n"
        "🎞️ Quality: *576p* | Aspect: *16:9*\n\n"
        f"{status}\n\n"
        "Audio mode: *Multiple audio tracks*",
        reply_markup=InlineKeyboardMarkup(keyboard),
        parse_mode=ParseMode.MARKDOWN,
    )


async def rec_aspect_callback(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    await query.answer("Stream probe ho raha hai...")
    parts = query.data.split(":")
    if len(parts) != 4:
        return
    selection_id, aspect = parts[1], f"{parts[2]}:{parts[3]}"
    pending = PENDING_RECORDINGS.get(selection_id)
    if not pending or pending["user_id"] != query.from_user.id:
        await _edit_callback_message(query, "❌ Yeh recording selection expire ho chuki hai.")
        return
    pending["aspect"] = aspect
    channel = refresh_channel(pending["channel"])
    pending["channel"] = channel
    pending["stream_url"] = channel.get("stream_url", pending["stream_url"])
    tracks = await probe_audio_tracks(
        pending["stream_url"], channel.get("cookie", ""), channel.get("user_agent", "")
    )
    pending["quality"] = "576p"
    pending["tracks"] = tracks
    status = _audio_statuses(tracks)
    keyboard = [[
        InlineKeyboardButton(
            "✅ Use All Audio Tracks",
            callback_data=f"rec_audio:{selection_id}:multi",
        )
    ]]
    await query.edit_message_text(
        "🔍 *Probing stream for audio tracks…*\n\n"
        f"{status}\n\n"
        "Audio mode: *Multiple audio tracks*",
        reply_markup=InlineKeyboardMarkup(keyboard),
        parse_mode=ParseMode.MARKDOWN,
    )


async def rec_audio_callback(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    await query.answer()
    parts = query.data.split(":")
    if len(parts) != 3:
        return
    selection_id, language = parts[1], parts[2]
    pending = PENDING_RECORDINGS.pop(selection_id, None)
    if not pending or pending["user_id"] != query.from_user.id:
        await _edit_callback_message(query, "❌ Yeh recording selection expire ho chuki hai.")
        return
    tracks = pending.get("tracks", [])
    audio_mode = "multi" if language == "multi" else "single"
    audio_index = _audio_index_for_language(tracks, language)
    try:
        await query.message.delete()
    except Exception:
        # If Telegram cannot delete the old menu, reuse it rather than losing
        # the only visible status message.
        await query.edit_message_text(
            f"⏺ *Recording start ho rahi hai…*\n"
            f"📺 {pending['channel']['channel_name']}\n"
            f"🎞️ {pending['quality']} | 🎧 "
            f"{'All Audio Tracks' if audio_mode == 'multi' else language.title()}",
            parse_mode=ParseMode.MARKDOWN,
        )
        status_message = query.message
    else:
        status_message = await context.bot.send_message(
            chat_id=query.message.chat_id,
            text=(
                f"⏺ *Recording start ho rahi hai…*\n"
                f"📺 {pending['channel']['channel_name']}\n"
                f"🎞️ {pending['quality']} | 🎧 "
                f"{'All Audio Tracks' if audio_mode == 'multi' else language.title()}"
            ),
            parse_mode=ParseMode.MARKDOWN,
        )
    await run_recording_job(
        update, context, pending["channel"], pending["duration_seconds"],
        pending["time_range_label"], pending["aspect"], pending["quality"],
        audio_index, audio_mode, tracks, status_message,
        past_range=pending.get("past_range"),
    )


async def run_recording_job(update, context, channel, duration_seconds,
                            time_range_label, aspect, quality, audio_index,
                            audio_mode, audio_tracks, msg, past_range=None):
    global _active_processes
    _active_processes += 1
    work_dir = None
    dash_proxy = None
    try:
        # The playlist is cached for browsing, but its signed CDN cookie must
        # be refreshed at recording time because it can expire sooner.
        channel = refresh_channel(channel)
        work_dir = f"/tmp/recording_{_secrets.token_hex(8)}"
        os.makedirs(work_dir, exist_ok=True)
        if past_range:
            range_start, range_end, range_now = _requested_range_datetimes(past_range)
            if range_start > range_now:
                wait_seconds = max(0, int((range_start - range_now).total_seconds()))
                await msg.edit_text(
                    "⏳ *Live recording start time ka wait ho raha hai…*\n"
                    f"🕐 `{time_range_label}`\n"
                    f"▶️ Recording {wait_seconds // 60}m {wait_seconds % 60}s baad start hogi.",
                    parse_mode=ParseMode.MARKDOWN,
                )
                await asyncio.sleep(wait_seconds)
                channel = refresh_channel(channel)
                past_range = None
                await msg.edit_text(
                    "⏺ *Real live recording start ho rahi hai…*\n"
                    f"📺 {channel['channel_name']}\n"
                    f"🕐 `{time_range_label}`",
                    parse_mode=ParseMode.MARKDOWN,
                )
            elif range_end > range_now:
                duration_seconds = max(
                    1, int((range_end - range_now).total_seconds()) + 1
                )
                channel = refresh_channel(channel)
                past_range = None
                await msg.edit_text(
                    "⏺ *Real live recording abhi se end time tak chalegi…*\n"
                    f"📺 {channel['channel_name']}\n"
                    f"🕐 `{time_range_label}`",
                    parse_mode=ParseMode.MARKDOWN,
                )
        if past_range:
            try:
                static_mpd = os.path.join(work_dir, "selected_dvr.mpd")
                selected_seconds = 0
                for dvr_attempt in range(3):
                    try:
                        _, selected_seconds, _ = _create_static_dash_mpd(
                            channel, *past_range, static_mpd
                        )
                        break
                    except ValueError as exc:
                        wait_seconds = _dvr_manifest_wait_seconds(exc, past_range)
                        if not wait_seconds or dvr_attempt == 2:
                            raise
                        await msg.edit_text(
                            "⏳ *DVR live edge tak pahunch raha hai…*\n"
                            f"🕐 `{time_range_label}`\n"
                            f"🔄 Manifest refresh {wait_seconds} sec baad…",
                            parse_mode=ParseMode.MARKDOWN,
                        )
                        await asyncio.sleep(wait_seconds)
                        channel = refresh_channel(channel)
                dash_proxy, proxy_mpd_url = _start_dash_proxy(static_mpd, channel)
                proxy_base_url = proxy_mpd_url.rsplit("/", 1)[0] + "/dash/"
                _set_static_mpd_base_url(static_mpd, proxy_base_url)
                channel = dict(channel)
                channel["key_stream_url"] = channel["stream_url"]
                channel["stream_url"] = proxy_mpd_url
                duration_seconds = selected_seconds
                await msg.edit_text(
                    "📼 *DVR window ke segments select ho rahe hain…*\n"
                    f"🕐 `{time_range_label}`\n"
                    "🔐 Signed DASH MPD prepare ho raha hai…",
                    parse_mode=ParseMode.MARKDOWN,
                )
            except (ET.ParseError, OSError, requests.RequestException, ValueError) as exc:
                await msg.edit_text(
                    f"❌ *DVR recording start nahi ho saki.*\n\n`{str(exc)[:900]}`",
                    parse_mode=ParseMode.MARKDOWN,
                )
                return
        bot_uname = BOTUSERNAME or context.bot.username or "bot"
        safe_ch = re.sub(r'[\\/*?:"<>|]', "_", channel["channel_name"])
        filename = f"[{safe_ch}]. Dishtv-DL.AAC.2.0.H264.-@{bot_uname}.mp4"
        out_file = os.path.join(work_dir, filename)
        user_obj = update.effective_user
        status = "failed"
        last_error = ""
        cancel_id = ""

        # A live DASH stream can return corrupt segments. Retry once with a
        # freshly signed playlist entry, but never upload an unvalidated file.
        for attempt in range(2):
            cancel_id = _secrets.token_hex(4)
            status, last_error, _ = await _run_recording_attempt(
                update, context, channel, duration_seconds,
                quality, aspect, audio_index, audio_mode, audio_tracks,
                msg, out_file, cancel_id,
            )
            if status in ("ok", "cancelled"):
                break
            if attempt == 0:
                if not past_range:
                    channel = refresh_channel(channel)
                try:
                    os.remove(out_file)
                except OSError:
                    pass
                await msg.edit_text(
                    "⚠️ *Stream segment corrupt/disconnected.*\n"
                    "Fresh stream se recording retry ho rahi hai…",
                    parse_mode=ParseMode.MARKDOWN,
                )

        if status == "cancelled":
            await msg.edit_text("❌ *Recording cancelled.*", parse_mode=ParseMode.MARKDOWN)
            return
        if status != "ok":
            await msg.edit_text(
                f"❌ *Recording failed or corrupt output detected!*\n\n"
                f"```{last_error[-1000:]}```",
                parse_mode=ParseMode.MARKDOWN,
            )
            return
        try:
            await msg.edit_text(
                _build_progress_msg(
                    filename, 100, duration_seconds, 0.0, channel, user_obj,
                    cancel_id, total_duration=duration_seconds,
                    status="Recording complete",
                ),
                parse_mode=ParseMode.MARKDOWN,
            )
        except Exception:
            pass
        file_size = os.path.getsize(out_file)
        size_mb = file_size / (1024 * 1024)
        mins, secs = divmod(duration_seconds, 60)
        dur_str = f"{mins}m {secs}s" if secs else f"{mins}m"
        caption = (
            f"📼 *{channel['channel_name']}*\n"
            f"🕐 {time_range_label}\n"
            f"🎞️ {quality} | 🎧 "
            f"{'All Audio Tracks' if audio_mode == 'multi' else ('Hindi' if audio_index == 0 else 'Selected')}\n"
            f"⏱ {dur_str} | 📦 {size_mb:.1f} MB"
        )
        await msg.edit_text(
            f"📤 *Uploading...* ({size_mb:.1f} MB)\n📺 {channel['channel_name']}",
            parse_mode=ParseMode.MARKDOWN,
        )
        try:
            with open(out_file, "rb") as f:
                await context.bot.send_video(
                    chat_id=update.effective_chat.id,
                    video=f, caption=caption, parse_mode=ParseMode.MARKDOWN,
                    supports_streaming=True, read_timeout=300, write_timeout=300,
                )
        except Exception:
            with open(out_file, "rb") as f:
                await context.bot.send_document(
                    chat_id=update.effective_chat.id,
                    document=f, caption=caption, parse_mode=ParseMode.MARKDOWN,
                    read_timeout=300, write_timeout=300,
                )
        await msg.delete()
    finally:
        if dash_proxy is not None:
            try:
                dash_proxy.shutdown()
                dash_proxy.server_close()
            except OSError:
                pass
        if work_dir and os.path.exists(work_dir):
            shutil.rmtree(work_dir, ignore_errors=True)
        _active_processes -= 1


async def channels_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    msg = await update.message.reply_text("📋 Channels list load ho rahi hai...")
    try:
        channels = get_channels()
    except Exception:
        await msg.edit_text("❌ Channels load nahi ho sake. Baad mein try karo.")
        return

    categories = {}
    for ch in channels:
        cat = ch.get("channelCategoryId", "Other")
        categories.setdefault(cat, []).append(ch["channel_name"])

    keyboard = [[InlineKeyboardButton(cat, callback_data=f"cat_{cat}")] for cat in sorted(categories.keys())]
    reply_markup = InlineKeyboardMarkup(keyboard)

    await msg.edit_text(
        f"📺 *JioTV Channels* ({len(channels)} total)\n\nCategory choose karo:",
        reply_markup=reply_markup,
        parse_mode=ParseMode.MARKDOWN
    )


async def category_callback(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    await query.answer()

    cat = query.data.replace("cat_", "")
    channels = get_channels()
    cat_channels = [c for c in channels if c.get("channelCategoryId") == cat]

    lines = [f"📺 *{cat}* ({len(cat_channels)} channels)\n"]
    for ch in cat_channels:
        catchup = " 📼" if ch.get("isCatchupAvailable") == "True" else ""
        lines.append(f"• {ch['channel_name']}{catchup}")

    text = "\n".join(lines)
    if len(text) > 4000:
        text = text[:4000] + "\n..."

    keyboard = [[InlineKeyboardButton("« Back", callback_data="back_categories")]]
    await query.edit_message_text(text, reply_markup=InlineKeyboardMarkup(keyboard), parse_mode=ParseMode.MARKDOWN)


async def back_callback(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    await query.answer()

    channels = get_channels()
    categories = {}
    for ch in channels:
        cat = ch.get("channelCategoryId", "Other")
        categories.setdefault(cat, []).append(ch["channel_name"])

    keyboard = [[InlineKeyboardButton(cat, callback_data=f"cat_{cat}")] for cat in sorted(categories.keys())]
    reply_markup = InlineKeyboardMarkup(keyboard)

    await query.edit_message_text(
        f"📺 *JioTV Channels* ({len(channels)} total)\n\nCategory choose karo:",
        reply_markup=reply_markup,
        parse_mode=ParseMode.MARKDOWN
    )


async def search_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not context.args:
        await update.message.reply_text("❌ Usage: `/search <channel name>`", parse_mode=ParseMode.MARKDOWN)
        return

    query = " ".join(context.args).lower()
    channels = get_channels()
    results = [c for c in channels if query in c["channel_name"].lower()]

    if not results:
        await update.message.reply_text(f"❌ `{query}` se koi channel nahi mila.", parse_mode=ParseMode.MARKDOWN)
        return

    lines = [f"🔍 *Search: {query}* ({len(results)} results)\n"]
    for ch in results[:20]:
        catchup = " 📼" if ch.get("isCatchupAvailable") == "True" else ""
        lines.append(f"• `{ch['channel_name']}`{catchup}")

    if len(results) > 20:
        lines.append(f"\n...aur {len(results) - 20} aur channels hain.")

    await update.message.reply_text("\n".join(lines), parse_mode=ParseMode.MARKDOWN)


# ── Owner-only commands ────────────────────────

@owner_only
async def setowner_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not context.args:
        await update.message.reply_text("❌ Usage: `/setowner <user_id>`", parse_mode=ParseMode.MARKDOWN)
        return
    new_owner = context.args[0].strip()
    os.environ["BOT_OWNER_ID"] = new_owner
    await update.message.reply_text(f"✅ Owner set to `{new_owner}`", parse_mode=ParseMode.MARKDOWN)


@owner_only
async def addadmin_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not context.args:
        await update.message.reply_text("❌ Usage: `/addadmin <user_id>`", parse_mode=ParseMode.MARKDOWN)
        return
    uid = context.args[0].strip()
    admins = get_admins()
    admins[uid] = {"added_by": update.effective_user.id, "time": datetime.now(IST).isoformat()}
    save_admins(admins)
    await update.message.reply_text(f"✅ Admin added: `{uid}`", parse_mode=ParseMode.MARKDOWN)


@owner_only
async def removeadmin_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not context.args:
        await update.message.reply_text("❌ Usage: `/removeadmin <user_id>`", parse_mode=ParseMode.MARKDOWN)
        return
    uid = context.args[0].strip()
    admins = get_admins()
    if uid in admins:
        del admins[uid]
        save_admins(admins)
        await update.message.reply_text(f"✅ Admin removed: `{uid}`", parse_mode=ParseMode.MARKDOWN)
    else:
        await update.message.reply_text(f"❌ `{uid}` admin list mein nahi hai.", parse_mode=ParseMode.MARKDOWN)


@owner_only
async def adminlist_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    admins = get_admins()
    if not admins:
        await update.message.reply_text("📌 Koi admin nahi hai.")
        return
    lines = ["👥 *Admin List*\n"]
    for uid, info in admins.items():
        lines.append(f"• `{uid}` (Added: {info.get('time', 'N/A')[:10]})")
    await update.message.reply_text("\n".join(lines), parse_mode=ParseMode.MARKDOWN)


@owner_only
async def proxy_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    proxy = os.environ.get("JIOTV_PROXY_URL", "only_owner")
    await update.message.reply_text(f"🌐 Proxy URL: `{proxy}`\n\n(Sirf owner ko visible)", parse_mode=ParseMode.MARKDOWN)

# ── Watermark position commands ─────────────────

@owner_only
async def left_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not context.args:
        await update.message.reply_text(
            "❌ Usage: `/left <pixels>`\nExample: `/left 70px`",
            parse_mode=ParseMode.MARKDOWN,
        )
        return
    offset = parse_pixel_value(context.args[0])
    if offset is None:
        await update.message.reply_text(
            "❌ Invalid value. Example: `/left 70px`",
            parse_mode=ParseMode.MARKDOWN,
        )
        return
    save_watermark_position("left", offset)
    await update.message.reply_text(
        f"✅ Watermark left edge se `{offset}px` par set kar diya.",
        parse_mode=ParseMode.MARKDOWN,
    )

@owner_only
async def right_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not context.args:
        await update.message.reply_text(
            "❌ Usage: `/right <pixels>`\nExample: `/right 20px`",
            parse_mode=ParseMode.MARKDOWN,
        )
        return
    offset = parse_pixel_value(context.args[0])
    if offset is None:
        await update.message.reply_text(
            "❌ Invalid value. Example: `/right 20px`",
            parse_mode=ParseMode.MARKDOWN,
        )
        return
    save_watermark_position("right", offset)
    await update.message.reply_text(
        f"✅ Watermark right edge se `{offset}px` par set kar diya.",
        parse_mode=ParseMode.MARKDOWN,
    )


# ── Cancel recording ──────────────────────────

async def cancel_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not context.args:
        await update.message.reply_text("❌ Usage: `/cancel <id>`", parse_mode=ParseMode.MARKDOWN)
        return
    cancel_id = context.args[0].strip()
    proc = ACTIVE_RECORDINGS.get(cancel_id)
    if not proc:
        await update.message.reply_text("❌ Recording nahi mila ya already khatam ho gaya.", parse_mode=ParseMode.MARKDOWN)
        return
    # Only allow the owner, admins, or the user who started it (checked via ACTIVE_RECORDINGS ownership)
    try:
        proc.kill()
    except Exception:
        pass
    ACTIVE_RECORDINGS.pop(cancel_id, None)
    await update.message.reply_text(f"✅ Recording `{cancel_id}` cancel kar diya.", parse_mode=ParseMode.MARKDOWN)


# ── Premium commands (owner/admin only) ───────

PREMIUM_PLANS = {
    "free trial": "Free Trial",
    "basic": "Basic",
    "standard": "Standard",
    "pro": "Pro",
    "lifetime": "Lifetime",
}


def parse_premium_args(args):
    """Return (timedelta, plan, error) for /premium_add arguments.

    The user ID is handled by the command itself. With no duration, the
    requested default is 30 days on the Standard plan. Plan names may contain
    spaces, such as "Free Trial". Minutes and hours are also supported.
    """
    if not args:
        return None, None, "missing"

    duration = args[0].strip().lower()
    consumed = 1
    if len(args) >= 2 and args[0].isdigit():
        unit_aliases = {
            "m": "m", "min": "m", "mins": "m",
            "minut": "m", "minute": "m", "minutes": "m",
            "h": "h", "hr": "h", "hrs": "h",
            "hour": "h", "hours": "h",
            "d": "d", "day": "d", "days": "d",
        }
        separate_unit = unit_aliases.get(args[1].strip().lower())
        if separate_unit:
            duration = f"{duration}{separate_unit}"
            consumed = 2
    plan_text = " ".join(args[consumed:]).strip().lower()

    if duration in ("forever", "lifetime"):
        if plan_text and plan_text != "lifetime":
            return None, None, "lifetime_plan"
        return None, "Lifetime", None

    # Plain numbers mean days. Compact values support minutes, hours and days.
    # Keep the old 30D/1h format readable for existing admins.
    if re.fullmatch(r"\d+[mMhHdD]", duration):
        delta = parse_duration_str(duration)
        if not delta:
            return None, None, "duration"
    elif duration.isdigit():
        days = int(duration)
        delta = timedelta(days=days) if days >= 1 else None
    else:
        return None, None, "duration"

    if not delta or delta.total_seconds() < 60:
        return None, None, "duration"

    plan = PREMIUM_PLANS.get(plan_text or "standard")
    if not plan:
        return None, None, "plan"
    if plan == "Lifetime":
        return None, "Lifetime", None
    return delta, plan, None

@owner_admin_only
async def premium_add_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not context.args:
        await update.message.reply_text(
            "❌ Usage: `/premium_add <user_id> [duration] [plan_name]`\n\n"
            "Examples:\n"
            "`/premium_add 123456789` — 30 days Standard\n"
            "`/premium_add 123456789 59m` — 59 minutes Standard\n"
            "`/premium_add 123456789 30 minute` — 30 minutes Standard\n"
            "`/premium_add 123456789 1h` — 1 hour Standard\n"
            "`/premium_add 123456789 2h Pro` — 2 hours Pro\n"
            "`/premium_add 123456789 24h` — 24 hours Standard\n"
            "`/premium_add 123456789 7` — 7 days Standard\n"
            "`/premium_add 123456789 90 Pro` — 90 days Pro\n"
            "`/premium_add 123456789 forever` — Lifetime",
            parse_mode=ParseMode.MARKDOWN
        )
        return

    uid = context.args[0].strip()
    if not uid.isdigit():
        await update.message.reply_text(
            "❌ Valid numeric user ID dijiye.",
            parse_mode=ParseMode.MARKDOWN
        )
        return

    duration, plan, error = parse_premium_args(context.args[1:] or ["30"])
    if error == "lifetime_plan":
        await update.message.reply_text(
            "❌ `forever`/`Lifetime` ke saath sirf `Lifetime` plan use karein.",
            parse_mode=ParseMode.MARKDOWN
        )
        return
    if error == "duration":
        await update.message.reply_text(
            "❌ Duration valid format mein dijiye: `30m`, `59m`, `1h`, "
            "`2h`, `24h` ya days ka whole number. `forever` bhi use kar sakte hain.",
            parse_mode=ParseMode.MARKDOWN
        )
        return
    if error == "plan":
        await update.message.reply_text(
            "❌ Invalid plan. Available plans: "
            "`Free Trial`, `Basic`, `Standard`, `Pro`, `Lifetime`.",
            parse_mode=ParseMode.MARKDOWN
        )
        return

    now = datetime.now(IST)
    expires_at = None if plan == "Lifetime" else now + duration
    users = get_premium_users()
    users[uid] = {
        "added_by": str(update.effective_user.id),
        "added_at": now.isoformat(),
        "expires_at": expires_at.isoformat() if expires_at else None,
        "duration": "forever" if plan == "Lifetime" else str(duration),
        "plan": plan,
    }
    save_premium_users(users)

    expiry_text = "Lifetime (no expiry)" if plan == "Lifetime" else (
        f"{expires_at.strftime('%d-%b-%Y %I:%M %p')}"
    )
    if plan == "Lifetime":
        duration_text = "Lifetime"
    else:
        total_seconds = int(duration.total_seconds())
        if total_seconds % 86400 == 0:
            duration_text = f"{total_seconds // 86400} days"
        elif total_seconds % 3600 == 0:
            duration_text = f"{total_seconds // 3600} hours"
        else:
            duration_text = f"{total_seconds // 60} minutes"
    await update.message.reply_text(
        f"✅ *Premium Added!*\n\n"
        f"👤 User: `{uid}`\n"
        f"📦 Plan: `{plan}`\n"
        f"⏳ Duration: `{duration_text}`\n"
        f"📅 Expires: `{expiry_text}`",
        parse_mode=ParseMode.MARKDOWN
    )


@owner_admin_only
async def premium_expire_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not context.args:
        await update.message.reply_text("❌ Usage: `/premium_expire <user_id>`", parse_mode=ParseMode.MARKDOWN)
        return
    uid = context.args[0].strip()
    users = get_premium_users()
    if uid in users:
        del users[uid]
        save_premium_users(users)
        await update.message.reply_text(
            f"✅ Premium immediately expired for `{uid}`.",
            parse_mode=ParseMode.MARKDOWN
        )
    else:
        await update.message.reply_text(f"❌ `{uid}` ka koi premium nahi mila.", parse_mode=ParseMode.MARKDOWN)


# ── Owner + Admin commands ─────────────────────

@owner_admin_only
async def broadcast_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not context.args:
        await update.message.reply_text("❌ Usage: `/broadcast <message>`", parse_mode=ParseMode.MARKDOWN)
        return
    message = " ".join(context.args)
    user_data = get_user_data()
    sent = 0
    failed = 0
    for uid in user_data:
        try:
            await context.bot.send_message(chat_id=uid, text=f"📢 *Broadcast*\n\n{message}", parse_mode=ParseMode.MARKDOWN)
            sent += 1
        except Exception:
            failed += 1
    await update.message.reply_text(f"✅ Broadcast sent: {sent} users\n❌ Failed: {failed} users")


# ── Main ───────────────────────────────────────

def main():
    if not BOT_TOKEN:
        logger.error("TELEGRAM_BOT_TOKEN set nahi hai!")
        return

    app_builder = Application.builder().token(BOT_TOKEN)
    if TELEGRAM_LOCAL_API_ENABLED:
        local_api_base = f"{TELEGRAM_LOCAL_API_URL}/bot"
        local_file_base = f"{TELEGRAM_LOCAL_API_URL}/file/bot"
        app_builder = app_builder.base_url(local_api_base).base_file_url(local_file_base)
        logger.info(
            "Local Telegram Bot API enabled; file limit %s.",
            telegram_limit_text(),
        )
    else:
        logger.info(
            "Telegram cloud Bot API enabled; file limits are %s download / %s upload.",
            telegram_limit_text(),
            telegram_upload_limit_text(),
        )
    app = app_builder.concurrent_updates(True).build()
    logger.info(
        "Group access policy: %s authorized group(s); all other groups will be left automatically. "
        "Private chat access: owner/premium only.",
        len(AUTHORIZED_GROUP_IDS - UNAUTHORIZED_GROUP_IDS),
    )

    # Always inspect the chat before any command or callback handler.
    app.add_handler(TypeHandler(Update, leave_unauthorized_group), group=-1)

    app.add_handler(CommandHandler("start", start))
    app.add_handler(CommandHandler("help", start))
    app.add_handler(CommandHandler("login", login_cmd))
    app.add_handler(CommandHandler("otp", otp_cmd))
    app.add_handler(CommandHandler("qualitymax", qualitymax_cmd))
    # Telegram command names are normally lowercase; accept the exact
    # user-facing `/Qualitymax` spelling as well.
    app.add_handler(MessageHandler(
        filters.Regex(r"^/Qualitymax(?:@\w+)?(?:\s|$)"),
        qualitymax_cmd,
    ))
    app.add_handler(CommandHandler("verify", verify_cmd))
    app.add_handler(CommandHandler("rec", rec_cmd))
    app.add_handler(CommandHandler("dl", rec_cmd))
    app.add_handler(CommandHandler("channels", channels_cmd))
    app.add_handler(CommandHandler("search", search_cmd))
    app.add_handler(CommandHandler("myinfo", myinfo))

    # Owner + Admin
    app.add_handler(CommandHandler("broadcast", broadcast_cmd))

    app.add_handler(CommandHandler("cancel", cancel_cmd))

    # Premium (owner/admin only)
    app.add_handler(CommandHandler("premium_add", premium_add_cmd))
    app.add_handler(CommandHandler("premium_expire", premium_expire_cmd))

    # Owner only
    app.add_handler(CommandHandler("setowner", setowner_cmd))
    app.add_handler(CommandHandler("addadmin", addadmin_cmd))
    app.add_handler(CommandHandler("removeadmin", removeadmin_cmd))
    app.add_handler(CommandHandler("adminlist", adminlist_cmd))
    app.add_handler(CommandHandler("proxy", proxy_cmd))
    app.add_handler(CommandHandler("left", left_cmd))
    app.add_handler(CommandHandler("right", right_cmd))

    app.add_handler(CallbackQueryHandler(category_callback, pattern="^cat_"))
    app.add_handler(CallbackQueryHandler(back_callback, pattern="^back_"))
    app.add_handler(CallbackQueryHandler(howto_verify_callback, pattern="^howto_verify$"))
    app.add_handler(CallbackQueryHandler(rec_aspect_callback, pattern=r"^rec_aspect:"))
    app.add_handler(CallbackQueryHandler(rec_audio_callback, pattern=r"^rec_audio:"))
    app.add_handler(CallbackQueryHandler(qualitymax_callback, pattern=r"^qualitymax:"))

    # Auto-register bot commands with Telegram (shows in "/" menu)
    commands = [
        BotCommand("start",    "Bot info aur commands dekho"),
        BotCommand("help",     "Bot info aur commands dekho"),
        BotCommand("qualitymax", "Reply video quality convert karo"),
        BotCommand("verify",   "Access unlock karo (40 min)"),
        BotCommand("rec",      "Catchup/recording link lo"),
        BotCommand("dl",       "DVR recording/download lo"),
        BotCommand("channels", "Channels list dekho"),
        BotCommand("search",   "Channel search karo"),
        BotCommand("myinfo",   "Apna info dekho"),
        BotCommand("broadcast","(Admin) Sabko message bhejo"),
        BotCommand("cancel",   "Recording cancel karo"),
        BotCommand("premium_add", "Owner/Admin premium add kare"),
        BotCommand("premium_expire", "Owner/Admin premium expire kare"),
        BotCommand("left",     "(Owner) Watermark left position set karo"),
        BotCommand("right",    "(Owner) Watermark right position set karo"),
    ]
    async def post_init(application):
        await application.bot.set_my_commands(commands)
        logger.info("Bot commands Telegram mein register ho gaye.")

    app.post_init = post_init

    logger.info("JioTV Telegram Bot start ho raha hai...")
    app.run_polling(allowed_updates=Update.ALL_TYPES)


if __name__ == "__main__":
    main()
