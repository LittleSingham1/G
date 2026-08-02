"""Helper to format recording progress messages for the bot.

Provides a single function `make_progress_text(...)` which returns the
multi-line progress block the bot can send to chats.
"""

from typing import Any


def make_progress_text(
    file_name: str,
    channel: str,
    progress_bar: str,
    percent: Any,
    recorded: str,
    duration: str,
    remaining: str,
    speed: str,
    platform: str,
    username: str,
    user_id: int,
    task_id: str,
) -> str:
    """Return formatted progress text for a recording.

    Parameters mirror the variables used in the example the user provided.
    """
    return (
        f"📄 File:\n"
        f"{file_name} {platform} {channel}  \n\n"
        f"Progress:\n"
        f"{progress_bar} {percent}%\n\n"
        f"Status: Downloading\n"
        f"Recorded: {recorded} / {duration}\n"
        f"Remaining: {remaining}\n"
        f"Speed: {speed}\n\n"
        f"Platform: {platform}\n"
        f"User: @{username}\n"
        f"User ID: {user_id}\n\n"
        f"❌ Cancel Command:\n"
        f"/cancel {task_id}"
    )
