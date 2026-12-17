"""
osu!Track — окно статистики и фоновый трекер.

Запуск:
    pythonw osu_play_log.pyw          — окно
    python osu_play_log.py --report  — текстовый отчёт
    pythonw osu_play_log.pyw --sync  — фоновый трекер без окна
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import io
import json
import os
import queue
import random
import re
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import threading
import time
import traceback
import unicodedata
import urllib.parse
import uuid
import urllib.request
import webbrowser
from datetime import date, datetime, timedelta
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

import tkinter as tk
from tkinter import filedialog, font as tkfont, messagebox, ttk

from diary_sync import SessionMonitor
from ui_assets import UI_CHIME_B64, UI_PREVIEW_B64
from osutrack import (
    OnlineWorker,
    fetch_custom_monthly_playcounts,
    fetch_custom_profile,
    fetch_monthly_playcounts,
    fetch_most_played,
    fetch_profile,
)
from beatmap_timing import analyze_beatmap_tempo
import i18n
from replay_tools import (
    find_embedded_replay,
    find_local_replay,
    open_replay,
    read_object_count,
    read_replay_duration,
    replay_download_url,
    replay_page_url,
    scan_replays,
    write_embedded_replay,
)
from playlog_core import (
    APP_NAME,
    APP_VERSION,
    MOD_LONG_NAMES,
    MODE_NAMES,
    MONTHS_SHORT,
    ParseError,
    PlayDB,
    SyncError,
    SyncResult,
    append_log,
    clean_text,
    detect_osu_dir,
    fmt_int,
    format_day_long,
    format_day_short,
    format_duration_ms,
    install_exception_logging,
    is_osu_dir,
    load_config,
    mods_from_text,
    mods_to_pretty,
    mods_to_str,
    plural,
    save_config,
    sync_once,
    ticks_to_datetime,
)
from pp_calc import AVAILABLE as PP_AVAILABLE, PPCalculator, backfill_pp


APP_DIR = Path(__file__).resolve().parent
if getattr(sys, "frozen", False):
    APP_DIR = Path(sys.executable).resolve().parent
    RESOURCE_DIR = Path(getattr(sys, "_MEIPASS", APP_DIR))
else:
    RESOURCE_DIR = APP_DIR
CONFIG_PATH = APP_DIR / "config.json"
DB_PATH = APP_DIR / "play_log.db"
LOG_DIR = APP_DIR / "logs"
LOG_PATH = LOG_DIR / "play_log.log"
SHOW_REQUEST = APP_DIR / ".show_request"
BACKUP_DIR = APP_DIR / "backups"
CACHE_DIR = APP_DIR / "cache"
AVATAR_CACHE = CACHE_DIR / "avatar.png"
COVER_CACHE = CACHE_DIR / "cover.png"
FLAG_DIR = CACHE_DIR / "flags"
TEAM_FLAG_DIR = CACHE_DIR / "team_flags"


def _migrate_storage_dirs() -> None:
    """Переносит старые логи и кэш картинок из корня в logs/ и cache/."""
    try:
        LOG_DIR.mkdir(parents=True, exist_ok=True)
        CACHE_DIR.mkdir(parents=True, exist_ok=True)
    except OSError:
        return

    old_log = APP_DIR / "play_log.log"
    if old_log.is_file():
        try:
            if not LOG_PATH.is_file():
                shutil.move(str(old_log), str(LOG_PATH))
            else:
                old_text = old_log.read_text(encoding="utf-8", errors="replace")
                if old_text:
                    with open(LOG_PATH, "a", encoding="utf-8") as handle:
                        handle.write(old_text)
                old_log.unlink()
        except OSError:
            pass

    for src, dst in (
        (APP_DIR / "avatar.png", AVATAR_CACHE),
        (APP_DIR / "cover.png", COVER_CACHE),
    ):
        if src.is_file():
            try:
                if not dst.is_file():
                    shutil.move(str(src), str(dst))
                else:
                    src.unlink()
            except OSError:
                pass

    for src_dir, dst_dir in (
        (APP_DIR / "flags", FLAG_DIR),
        (APP_DIR / "team_flags", TEAM_FLAG_DIR),
    ):
        if src_dir.is_dir():
            try:
                dst_dir.mkdir(parents=True, exist_ok=True)
                for item in list(src_dir.iterdir()):
                    target = dst_dir / item.name
                    if item.is_file() and not target.exists():
                        shutil.move(str(item), str(target))
                    elif item.is_file():
                        item.unlink()
                try:
                    src_dir.rmdir()
                except OSError:
                    pass
            except OSError:
                pass
APP_ICON = RESOURCE_DIR / "app_icon.png"
MOD_ICON_DIR = RESOURCE_DIR / "images" / "mods"
SERVER_ICON_DIR = RESOURCE_DIR / "images" / "servers"
APP_BG_DARK_KEY = "#15141b"
APP_BG_LIGHT_KEY = "#f5f4f8"
MAPS_MOD_FILTERS: Tuple[Tuple[str, int, str], ...] = (
    ("HD", 1 << 3, "hd.png"),
    ("HR", 1 << 4, "hr.png"),
    ("DT", 1 << 6, "dt.png"),
    ("FL", 1 << 10, "fl.png"),
    ("NF", 1 << 0, "nf.png"),
    ("EZ", 1 << 1, "ez.png"),
    ("HT", 1 << 8, "ht.png"),
    ("SO", 1 << 12, "so.png"),
    ("NM", 0, "nm.png"),
)
MAPS_MOD_BITS = {
    **{name: bit for name, bit, _icon in MAPS_MOD_FILTERS},
    "NC": 1 << 9,
}
PRIVATE_SERVERS: Tuple[Tuple[str, str, str], ...] = (
    ("Akatsuki", "https://akatsuki.gg", "akatsuki.gg"),
    ("Ripple", "https://ripple.moe", "ripple.moe"),
)
QUALITY_MOD_FILTERS = ("NM", "NF", "EZ", "HD", "HR", "DT", "NC", "HT", "FL", "SO")

POLL_SECONDS = 20
QUALITY_DAYS = 30
DEFAULT_TAB_ORDER = ("maps", "days", "summary", "quality")

LIGHT_PALETTE = {
    "BG": "#f4f4f7",
    "CARD": "#ffffff",
    "DARK": "#1f1f28",
    "DARK_SOFT": "#2c2c39",
    "PINK": "#ff66aa",
    "TEXT": "#25252d",
    "MUTED": "#8a8a94",
    "BORDER": "#e3e3ea",
    "ERROR": "#c62828",
    "ROW_ODD": "#fbfbfd",
    "ROW_TODAY": "#fff0f7",
    "ROW_FAILED": "#fff0f0",
    "ROW_GROUP": "#f7f7fa",
    "GRID": "#e9e9ef",
    "GRID_SOFT": "#efeff4",
    "TRACK": "#ececf2",
    "VALUE_TEXT": "#6c6c78",
    "TOOLTIP_BG": "#fffdf6",
    "TOOLTIP_BORDER": "#d4d4e0",
    "SELECT_BG": "#ffc2dd",
    "TAB_BG": "#f4f4f7",
    "TAB_SELECTED": "#ffffff",
    "HEADER_SUBTLE": "#b9b9c6",
    "BUTTON_TEXT": "#1c1c24",
    "BUTTON_TEXT_ALT": "#f2f2f7",
    "BUTTON_ACTIVE": "#3a3a49",
    "BLUE": "#4a90e2",
    "ORANGE": "#f0a04b",
    "PURPLE": "#9b59b6",
    "RED": "#e05b5b",
    "GREEN": "#33a474",
}

DARK_PALETTE = {
    "BG": "#14141a",
    "CARD": "#1e1e27",
    "DARK": "#0f0f15",
    "DARK_SOFT": "#292935",
    "PINK": "#ff66aa",
    "TEXT": "#ececf4",
    "MUTED": "#9a9aac",
    "BORDER": "#353542",
    "ERROR": "#ff7070",
    "ROW_ODD": "#24242e",
    "ROW_TODAY": "#35242d",
    "ROW_FAILED": "#3b2328",
    "ROW_GROUP": "#2b2b37",
    "GRID": "#343440",
    "GRID_SOFT": "#2e2e3a",
    "TRACK": "#2a2a35",
    "VALUE_TEXT": "#b9b9c8",
    "TOOLTIP_BG": "#2b2b37",
    "TOOLTIP_BORDER": "#4b4b5b",
    "SELECT_BG": "#5b2f47",
    "TAB_BG": "#1e1e27",
    "TAB_SELECTED": "#353542",
    "HEADER_SUBTLE": "#b9b9c6",
    "BUTTON_TEXT": "#1c1c24",
    "BUTTON_TEXT_ALT": "#ececf4",
    "BUTTON_ACTIVE": "#3a3a49",
    "BLUE": "#5aa2f0",
    "ORANGE": "#f0a04b",
    "PURPLE": "#b07acc",
    "RED": "#ff7070",
    "GREEN": "#4fc28f",
}

THEMES = {"light": LIGHT_PALETTE, "dark": DARK_PALETTE}
THEME_NAMES = {
    "system": "Системная",
    "light": "Светлая",
    "dark": "Тёмная",
}
CUSTOM_THEMES: Dict[str, Dict[str, object]] = {}


def display_player_name(value: object) -> str:
    return clean_text(value)


def load_custom_themes() -> None:
    """Темы из папки themes: имя, dark и цвета палитры."""
    CUSTOM_THEMES.clear()
    for key in list(THEMES.keys()):
        if key not in ("light", "dark"):
            THEMES.pop(key, None)
    for key in list(THEME_NAMES.keys()):
        if key not in ("system", "light", "dark"):
            THEME_NAMES.pop(key, None)
    for directory in (RESOURCE_DIR / "themes", APP_DIR / "themes"):
        if not directory.is_dir():
            continue
        try:
            paths = sorted(directory.glob("*.json"))
        except OSError:
            continue
        for path in paths:
            try:
                data = json.loads(path.read_text(encoding="utf-8"))
            except (OSError, ValueError):
                continue
            if not isinstance(data, dict):
                continue
            theme_id = path.stem.strip().lower()
            if not theme_id or theme_id in ("light", "dark", "system"):
                continue
            dark = bool(data.get("dark"))
            palette = dict(DARK_PALETTE if dark else LIGHT_PALETTE)
            colors = data.get("colors")
            if isinstance(colors, dict):
                for key, value in colors.items():
                    if (
                        isinstance(key, str)
                        and key in palette
                        and isinstance(value, str)
                        and re.fullmatch(r"#[0-9a-fA-F]{6}", value)
                    ):
                        palette[key] = value
            name = str(data.get("name") or theme_id)
            CUSTOM_THEMES[theme_id] = {
                "name": name,
                "dark": dark,
                "palette": palette,
            }
            THEMES[theme_id] = palette
            THEME_NAMES[theme_id] = name


load_custom_themes()


def theme_display_name(value: str) -> str:
    key = str(value or "system").strip().lower()
    return THEME_NAMES.get(key, key)


def theme_is_dark(value: str) -> bool:
    key = resolve_theme(value)
    if key == "dark":
        return True
    info = CUSTOM_THEMES.get(key)
    if info:
        return bool(info.get("dark"))
    return False


def _color_is_light(color: str) -> bool:
    raw = str(color or "").strip().lstrip("#")
    if len(raw) != 6:
        return False
    try:
        red = int(raw[0:2], 16)
        green = int(raw[2:4], 16)
        blue = int(raw[4:6], 16)
    except ValueError:
        return False
    return (0.299 * red + 0.587 * green + 0.114 * blue) > 150


def _system_theme() -> str:
    """Тема Windows: 0 в реестре — тёмная, 1 — светлая."""
    if os.name == "nt":
        try:
            import winreg
            with winreg.OpenKey(
                winreg.HKEY_CURRENT_USER,
                r"Software\Microsoft\Windows\CurrentVersion\Themes"
                r"\Personalize",
            ) as key:
                value, _ = winreg.QueryValueEx(key, "AppsUseLightTheme")
            return "light" if int(value) else "dark"
        except (OSError, ValueError, ImportError):
            pass
    return "light"


def _system_language() -> str:
    """Язык интерфейса Windows, если для него есть перевод."""
    code = ""
    if os.name == "nt":
        try:
            import ctypes
            lang_id = ctypes.windll.kernel32.GetUserDefaultUILanguage()
            buffer = ctypes.create_unicode_buffer(85)
            if ctypes.windll.kernel32.GetLocaleInfoW(
                lang_id, 0x59, buffer, len(buffer)
            ):
                code = buffer.value.strip().lower()
        except Exception:
            code = ""
    if not code:
        try:
            import locale
            code = (locale.getdefaultlocale()[0] or "").split("_")[0].lower()
        except Exception:
            code = ""
    available = i18n.available_languages() or ["en"]
    if code in available:
        return code
    return "en" if "en" in available else available[0]


def resolve_theme(value: str) -> str:
    key = str(value or "system").strip().lower()
    if key in ("", "system", "auto") or key not in THEMES:
        return _system_theme()
    return key


def resolve_language(value: str) -> str:
    key = str(value or "system").strip().lower()
    if key in ("", "system", "auto"):
        return _system_language()
    available = i18n.available_languages()
    if available and key not in available:
        return _system_language()
    return key


def apply_palette(name: str) -> None:
    key = str(name or "system").lower()
    if key not in THEMES:
        key = resolve_theme(key)
    palette = THEMES.get(key, LIGHT_PALETTE)
    globals().update(palette)


apply_palette("light")

MONTHS_NOMINATIVE = (
    "Январь", "Февраль", "Март", "Апрель", "Май", "Июнь",
    "Июль", "Август", "Сентябрь", "Октябрь", "Ноябрь", "Декабрь",
)

RUN_KEY = r"Software\Microsoft\Windows\CurrentVersion\Run"
RUN_VALUE = "OsuPlayLog"
PP_FORMULA_VERSION = "3"
REPLAY_META_VERSION = "3"
_TRACKER_MUTEX = None
_GUI_MUTEX = None
_SHOW_EVENT = None
GUI_MUTEX_NAME = "Local\\OsuPlayLogGui"
SHOW_EVENT_NAME = "Local\\OsuPlayLogShow"


def _pythonw_path() -> Path:
    exe = Path(sys.executable)
    if exe.name.lower() != "pythonw.exe":
        candidate = exe.with_name("pythonw.exe")
        if candidate.is_file():
            return candidate
    return exe


def _gui_mutex_exists() -> bool:
    if os.name != "nt":
        return False
    try:
        import ctypes
        kernel32 = ctypes.windll.kernel32
        handle = kernel32.OpenMutexW(0x00100000, False, GUI_MUTEX_NAME)
        if handle:
            kernel32.CloseHandle(handle)
            return True
    except Exception:
        pass
    return False


def _acquire_gui_mutex() -> bool:
    global _GUI_MUTEX, _SHOW_EVENT
    if os.name != "nt":
        return True
    try:
        import ctypes
        kernel32 = ctypes.windll.kernel32
        handle = kernel32.CreateMutexW(None, False, GUI_MUTEX_NAME)
        if not handle:
            _GUI_MUTEX = None
            return True
        if kernel32.GetLastError() == 183:
            kernel32.CloseHandle(handle)
            _GUI_MUTEX = None
            return False
        _GUI_MUTEX = handle
        _SHOW_EVENT = kernel32.CreateEventW(None, False, False, SHOW_EVENT_NAME)
        return True
    except Exception:
        _GUI_MUTEX = None
        return True


def _signal_existing_gui() -> None:
    if os.name != "nt":
        return
    try:
        import ctypes
        kernel32 = ctypes.windll.kernel32
        ev = kernel32.OpenEventW(0x0002, False, SHOW_EVENT_NAME)
        if ev:
            kernel32.SetEvent(ev)
            kernel32.CloseHandle(ev)
    except Exception:
        pass


def _focus_existing_gui() -> None:
    if os.name != "nt":
        return
    try:
        import ctypes
        from ctypes import wintypes

        user32 = ctypes.windll.user32
        GWL_STYLE = -16
        GW_OWNER = 4
        WS_CAPTION = 0x00C00000
        found = []

        @ctypes.WINFUNCTYPE(wintypes.BOOL, wintypes.HWND, wintypes.LPARAM)
        def enum_proc(hwnd, _lparam):
            if user32.GetWindow(hwnd, GW_OWNER):
                return True
            style = user32.GetWindowLongW(hwnd, GWL_STYLE)
            if (style & WS_CAPTION) != WS_CAPTION:
                return True
            length = user32.GetWindowTextLengthW(hwnd)
            if length:
                buffer = ctypes.create_unicode_buffer(length + 1)
                user32.GetWindowTextW(hwnd, buffer, length + 1)
                title = buffer.value
                if (
                    title == APP_NAME
                    or title.startswith(f"{APP_NAME} ")
                    or title.startswith(f"{APP_NAME} — ")
                ):
                    rect = wintypes.RECT()
                    if user32.GetWindowRect(hwnd, ctypes.byref(rect)):
                        w = rect.right - rect.left
                        h = rect.bottom - rect.top
                        if rect.left > -30000 and (w < 400 or h < 300):
                            return True
                    found.append(hwnd)
                    return False
            return True

        user32.EnumWindows(enum_proc, 0)
        if found:
            hwnd = found[0]
            user32.ShowWindow(hwnd, 9)
            user32.SetForegroundWindow(hwnd)
    except Exception:
        pass


def _release_gui_mutex() -> None:
    global _GUI_MUTEX, _SHOW_EVENT
    if _SHOW_EVENT and os.name == "nt":
        try:
            import ctypes
            ctypes.windll.kernel32.CloseHandle(_SHOW_EVENT)
        except Exception:
            pass
    _SHOW_EVENT = None
    if _GUI_MUTEX and os.name == "nt":
        try:
            import ctypes
            ctypes.windll.kernel32.CloseHandle(_GUI_MUTEX)
        except Exception:
            pass
    _GUI_MUTEX = None


def _spawn_background_tracker() -> None:
    if os.name != "nt" or _gui_mutex_exists():
        return
    try:
        if getattr(sys, "frozen", False):
            command = [sys.executable, "--sync"]
        else:
            command = [
                str(_pythonw_path()),
                str(APP_DIR / "osu_play_log.pyw"),
                "--sync",
            ]
        env = os.environ.copy()
        for key in (
            "_PYI_APPLICATION_HOME_DIR",
            "_PYI_PARENT_PROCESS_LEVEL",
            "_PYI_ARCHIVE_FILE",
            "_PYI_SPLASH_IPC",
            "_MEIPASS2",
        ):
            env.pop(key, None)
        subprocess.Popen(
            command,
            cwd=str(APP_DIR),
            creationflags=0x08000000,
            close_fds=True,
            env=env,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )
    except OSError as exc:
        append_log(LOG_PATH, f"Не удалось запустить фоновый трекер: {exc}")


def autostart_command(sync_only: bool = False) -> str:
    flag = "--sync" if sync_only else "--tray"
    if getattr(sys, "frozen", False):
        return f'"{Path(sys.executable)}" {flag}'
    return f'"{_pythonw_path()}" "{APP_DIR / "osu_play_log.pyw"}" {flag}'


def _normalize_command(value: str) -> str:
    return " ".join(str(value).strip().lower().split())


def autostart_enabled() -> bool:
    if os.name != "nt":
        return False
    try:
        import winreg
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, RUN_KEY) as key:
            value, _ = winreg.QueryValueEx(key, RUN_VALUE)
        norm = _normalize_command(value)
        return norm in (
            _normalize_command(autostart_command(False)),
            _normalize_command(autostart_command(True)),
        )
    except (OSError, ImportError):
        return False


def set_autostart(enabled: bool) -> None:
    if os.name != "nt":
        raise RuntimeError("Автозапуск поддерживается только в Windows")
    import winreg
    if enabled:
        with winreg.CreateKey(winreg.HKEY_CURRENT_USER, RUN_KEY) as key:
            winreg.SetValueEx(key, RUN_VALUE, 0, winreg.REG_SZ, autostart_command())
    else:
        try:
            with winreg.OpenKey(winreg.HKEY_CURRENT_USER, RUN_KEY, 0, winreg.KEY_SET_VALUE) as key:
                winreg.DeleteValue(key, RUN_VALUE)
        except FileNotFoundError:
            pass


class SyncWorker(threading.Thread):
    def __init__(self, osu_dir: str, db_path: Path, interval: int, out_queue: "queue.Queue"):
        super().__init__(name="osu-playlog-sync", daemon=True)
        self.osu_dir = osu_dir
        self.db_path = db_path
        self.interval = interval
        self.out_queue = out_queue
        self.stop_event = threading.Event()
        self.wake_event = threading.Event()
        self._force_next = False

    def request_sync(self) -> None:
        self._force_next = True
        self.wake_event.set()

    def stop_worker(self) -> None:
        self.stop_event.set()
        self.wake_event.set()

    def run(self) -> None:
        db: Optional[PlayDB] = None
        try:
            db = PlayDB(self.db_path)
            while not self.stop_event.is_set():
                force = self._force_next
                self._force_next = False
                try:
                    result = sync_once(
                        db,
                        self.osu_dir,
                        status_cb=lambda text: self.out_queue.put(("status", text)),
                        force=force,
                    )
                    self.out_queue.put(("result", result))
                except SyncError as exc:
                    self.out_queue.put(("error", str(exc)))
                except ParseError as exc:
                    self.out_queue.put(("error", f"Не удалось прочитать данные osu!: {exc}"))
                except Exception as exc:
                    self.out_queue.put(("error", f"Ошибка синхронизации: {exc}"))

                self.wake_event.wait(self.interval)
                self.wake_event.clear()
        except Exception as exc:
            self.out_queue.put(("error", f"Не удалось открыть базу программы: {exc}"))
        finally:
            if db is not None:
                db.close()


class PPWorker(threading.Thread):
    def __init__(self, db_path: Path, songs_dir: Path, out_queue: "queue.Queue"):
        super().__init__(name="osu-playlog-pp", daemon=True)
        self.db_path = db_path
        self.songs_dir = songs_dir
        self.out_queue = out_queue
        self.stop_event = threading.Event()

    def stop_worker(self) -> None:
        self.stop_event.set()

    def run(self) -> None:
        db: Optional[PlayDB] = None
        try:
            db = PlayDB(self.db_path)
            calculator = PPCalculator(self.songs_dir)
            count = backfill_pp(
                db,
                calculator,
                batch_size=250,
                progress=lambda done: self.out_queue.put(("pp_progress", done)),
                stop_event=self.stop_event,
            )
            self.out_queue.put(("pp_done", count))
        except Exception as exc:
            self.out_queue.put(("pp_error", str(exc)))
        finally:
            if db is not None:
                db.close()


def _attach_autohide_scrollbar(
    tree: ttk.Treeview, scroll: ttk.Scrollbar, orient: str
) -> None:
    """Прячет полосу прокрутки, когда содержимое помещается целиком."""

    def on_change(first, last) -> None:
        scroll.set(first, last)
        try:
            needed = not (
                float(first) <= 0.0 and float(last) >= 1.0
            )
        except (TypeError, ValueError):
            needed = True
        try:
            if needed:
                if not scroll.winfo_ismapped():
                    scroll.grid()
            else:
                scroll.grid_remove()
        except tk.TclError:
            pass

    if str(orient).startswith("h"):
        tree.configure(xscrollcommand=on_change)
    else:
        tree.configure(yscrollcommand=on_change)


_DARK_POPUPS = []


def _popup_windows(popup):
    windows = []
    if popup.window is not None:
        windows.append(popup.window)
    for child in popup.children:
        windows.extend(_popup_windows(child))
    return windows


def _popup_contains(popup, widget) -> bool:
    try:
        top = widget.winfo_toplevel()
    except tk.TclError:
        return False
    return any(top is window for window in _popup_windows(popup))


def _popup_is_anchor(popup, widget) -> bool:
    anchor = popup.anchor
    if anchor is None:
        return False
    try:
        current = widget
        while current is not None:
            if current is anchor:
                return True
            current = current.master
    except tk.TclError:
        return False
    return False


def _popup_global_click(event) -> None:
    for popup in list(_DARK_POPUPS):
        if _popup_contains(popup, event.widget):
            continue
        if _popup_is_anchor(popup, event.widget):
            continue
        popup.close()


def _popup_global_escape(event) -> None:
    for popup in list(_DARK_POPUPS):
        popup.close()


class DarkPopup:
    """Небольшое меню-панель без нативной белой рамки."""

    def __init__(self, root, anchor=None, owner=None):
        self.root = root
        self.anchor = anchor
        self.owner = owner
        self.window = None
        self.children = []
        self._rows = []

    def show(self, items, x=None, y=None):
        self.close()
        window = tk.Toplevel(self.root)
        window.withdraw()
        window.overrideredirect(True)
        window.configure(bg=BORDER)
        try:
            window.attributes("-topmost", True)
        except tk.TclError:
            pass
        outer = tk.Frame(
            window, bg=CARD, highlightbackground=BORDER,
            highlightthickness=1, bd=0,
        )
        outer.pack(fill="both", expand=True, padx=1, pady=1)
        self.window = window
        self._rows = []
        for item in items:
            kind = item[0]
            if kind == "separator":
                tk.Frame(outer, bg=BORDER, height=1).pack(
                    fill="x", padx=6, pady=4
                )
                continue
            row = tk.Frame(outer, bg=CARD, cursor="hand2")
            row.pack(fill="x")
            mark = None
            if kind in ("check", "radio"):
                mark = tk.Label(
                    row, text=" ", width=2, anchor="w", bg=CARD,
                    fg=PINK, font=("Segoe UI", 9),
                )
                mark.pack(side="left", padx=(6, 0), pady=4)
            label = tk.Label(
                row, text=str(item[1]), anchor="w", bg=CARD, fg=TEXT,
                font=("Segoe UI", 9),
            )
            label.pack(side="left", fill="x", expand=True, padx=(0, 10), pady=4)
            arrow = None
            if kind == "cascade":
                arrow = tk.Label(
                    row, text="▸", anchor="e", bg=CARD, fg=MUTED,
                    font=("Segoe UI", 9),
                )
                arrow.pack(side="right", padx=(0, 6), pady=4)
            record = {
                "kind": kind, "row": row, "mark": mark, "label": label,
                "arrow": arrow, "item": item,
            }
            self._rows.append(record)

            def on_enter(_event, rec=record):
                for widget in (rec["row"], rec["mark"], rec["label"], rec["arrow"]):
                    if widget is not None:
                        widget.configure(bg=ROW_GROUP)

            def on_leave(_event, rec=record):
                for widget in (rec["row"], rec["mark"], rec["label"], rec["arrow"]):
                    if widget is not None:
                        widget.configure(bg=CARD)

            for widget in (row, mark, label, arrow):
                if widget is None:
                    continue
                widget.bind("<Enter>", on_enter)
                widget.bind("<Leave>", on_leave)
                widget.bind(
                    "<Button-1>",
                    lambda _event, rec=record: self._activate(rec),
                )
        self._refresh_marks()
        window.update_idletasks()
        width = max(150, window.winfo_reqwidth())
        height = max(20, window.winfo_reqheight())
        if x is None:
            x = (
                self.anchor.winfo_rootx()
                if self.anchor is not None
                else self.root.winfo_rootx()
            )
        if y is None:
            y = (
                self.anchor.winfo_rooty() + self.anchor.winfo_height()
                if self.anchor is not None
                else self.root.winfo_rooty()
            )
        screen_w = self.root.winfo_screenwidth()
        screen_h = self.root.winfo_screenheight()
        x = max(0, min(int(x), screen_w - width - 4))
        y = max(0, min(int(y), screen_h - height - 4))
        window.geometry(f"+{x}+{y}")
        window.deiconify()
        window.lift()
        try:
            window.focus_set()
        except tk.TclError:
            pass
        window.bind("<FocusOut>", self._on_focus_out)
        window.bind("<Escape>", lambda _event: self.close())
        if self.owner is None:
            _DARK_POPUPS.append(self)
            if not getattr(self.root, "_dark_popup_bound", False):
                self.root.bind_all("<Button-1>", _popup_global_click, add="+")
                self.root.bind_all("<Escape>", _popup_global_escape, add="+")
                self.root._dark_popup_bound = True
        return window

    def _refresh_marks(self) -> None:
        if self.window is None:
            return
        try:
            if not self.window.winfo_exists():
                return
        except tk.TclError:
            return
        for record in self._rows:
            mark = record["mark"]
            if mark is None:
                continue
            try:
                if not mark.winfo_exists():
                    continue
            except tk.TclError:
                continue
            item = record["item"]
            if record["kind"] == "check":
                mark.configure(text="✓" if bool(item[2].get()) else " ")
            elif record["kind"] == "radio":
                mark.configure(
                    text="●" if item[2].get() == item[3] else " "
                )

    def _activate(self, record) -> None:
        kind = record["kind"]
        item = record["item"]
        if kind == "check":
            variable = item[2]
            variable.set(not bool(variable.get()))
            self._refresh_marks()
            command = item[3]
            if command is not None:
                command()
            self._refresh_marks()
        elif kind == "radio":
            variable, value = item[2], item[3]
            variable.set(value)
            self._refresh_marks()
            command = item[4]
            if command is not None:
                command()
            self._refresh_marks()
        elif kind == "command":
            command = item[2]
            self.close()
            if command is not None:
                command()
        elif kind == "cascade":
            self._open_child(record)

    def _open_child(self, record) -> None:
        builder = record["item"][2]
        try:
            items = builder()
        except Exception:
            return
        self._close_children()
        row = record["row"]
        x = row.winfo_rootx() + row.winfo_width() - 2
        y = row.winfo_rooty()
        child = DarkPopup(self.root, anchor=self.anchor, owner=self)
        child.show(items, x=x, y=y)
        self.children.append(child)

    def _close_children(self) -> None:
        for child in list(self.children):
            child.close()
        self.children = []

    def _on_focus_out(self, event) -> None:
        if event.widget is not self.window:
            return
        self.root.after(120, self._check_focus)

    def _check_focus(self) -> None:
        if self.window is None:
            return
        try:
            focus = self.root.focus_get()
        except (tk.TclError, KeyError):
            focus = None
        if focus is None:
            self.root.after(80, self._check_focus_none)
            return
        if _popup_contains(self, focus) or _popup_is_anchor(self, focus):
            return
        self.close()

    def _check_focus_none(self) -> None:
        if self.window is None:
            return
        try:
            focus = self.root.focus_get()
        except (tk.TclError, KeyError):
            focus = None
        if focus is not None and (
            _popup_contains(self, focus) or _popup_is_anchor(self, focus)
        ):
            return
        if focus is None:
            self.close()

    def close(self) -> None:
        self._close_children()
        window = self.window
        self.window = None
        if window is not None:
            try:
                window.destroy()
            except tk.TclError:
                pass
        if self.owner is not None:
            try:
                self.owner.children.remove(self)
            except ValueError:
                pass
        else:
            try:
                _DARK_POPUPS.remove(self)
            except ValueError:
                pass


class App:
    def __init__(
        self,
        root: tk.Tk,
        config_path: Path = CONFIG_PATH,
        db_path: Path = DB_PATH,
        osu_dir_override: Optional[str] = None,
    ):
        init_t0 = time.perf_counter()
        self.root = root
        self.config_path = Path(config_path)
        self.db_path = Path(db_path)
        self.config = load_config(self.config_path)
        self._cleanup_previous_build()
        self.dir_override_used = bool(osu_dir_override)
        i18n.load_language(resolve_language(self.config.language))
        i18n.install()
        self._load_custom_font()
        self._window_icon_photo = None
        self._header_icon_photo = None
        self._header_icon_image = None
        self._load_window_icon()
        self._base_tk_scaling = float(root.tk.call("tk", "scaling"))
        apply_palette(resolve_theme(self.config.theme))
        self._apply_font_scale()

        self.db = PlayDB(self.db_path)
        try:
            if self.db.total_plays() > 0:
                self._backup_now()
        except sqlite3.Error:
            pass
        try:
            if self.db.get_meta("pp_formula_version", "") != PP_FORMULA_VERSION:
                self.db.conn.execute(
                    "UPDATE plays SET pp=NULL, pp_checked=0 WHERE mode=0"
                )
                self.db.conn.execute(
                    "UPDATE plays SET pp_checked=1 "
                    "WHERE mode=0 AND ((mods & 128) != 0 OR (mods & 8192) != 0)"
                )
                self.db.conn.execute(
                    "UPDATE plays SET pp_checked=1 "
                    "WHERE mode=0 AND source LIKE 'replay%' AND completed=0"
                )
                self.db.conn.commit()
                self.db.set_meta("pp_formula_version", PP_FORMULA_VERSION)
                self.db.set_meta("pp_official_day", "")
        except sqlite3.Error:
            pass

        detected = osu_dir_override or self.config.osu_dir or detect_osu_dir()
        self.osu_dir: Optional[str] = detected if detected and is_osu_dir(detected) else None
        if self.osu_dir and self.config.osu_dir != self.osu_dir:
            self.config.osu_dir = self.osu_dir
            try:
                save_config(self.config_path, self.config)
            except OSError:
                pass

        local_player = self.db.most_common_player()
        self._auto_player_pending = (
            not local_player
            and not str(self.config.osu_user or "").strip()
        )
        if "player_filter" not in self.config.data:
            self.player_filter = str(
                self.config.osu_user or local_player
            ).strip()
            self.config.player_filter = self.player_filter
            try:
                save_config(self.config_path, self.config)
            except OSError:
                pass
        else:
            self.player_filter = str(self.config.player_filter or "").strip()
        self.db.set_meta("local_player", local_player)
        self.db.set_player_filter(self.player_filter)

        if "osu_user" not in self.config.data or not self.config.osu_user:
            self.config.osu_user = (
                str(self.config.player_filter or "").strip()
                or local_player
            )
            try:
                save_config(self.config_path, self.config)
            except OSError:
                pass
        self.osu_user = str(
            self.config.osu_user or self.player_filter or local_player
        ).strip()
        stored_user = self.db.get_meta("osu_username", "").strip()
        stored_id = self.db.get_meta("osu_user_id", "").strip()
        if self.osu_user and stored_user and (
            self.osu_user.casefold() != stored_user.casefold()
            and self.osu_user != stored_id
        ):
            self.db.set_meta("osu_profile_day", "")
            self.db.set_meta("osutrack_update_day", "")

        self.out_queue: "queue.Queue" = queue.Queue()
        self.worker: Optional[SyncWorker] = None
        self.pp_worker: Optional[PPWorker] = None
        self.session_monitor: Optional[SessionMonitor] = None
        self.online_worker: Optional[OnlineWorker] = None
        self.tray_icon = None
        self.profile_avatar_photo = None
        self.profile_cover_image = None
        self.profile_cover_photo = None
        self._cover_photo_key = None
        self._profile_canvas_size = (0, 0)
        self._custom_background_image = None
        self._custom_background_key = None
        self._app_bg_window = None
        self._app_bg_label = None
        self._app_bg_photo = None
        self._app_bg_photo_key = None
        self._app_bg_frame = None
        self._app_bg_containers = []
        self._app_bg_text_labels = []
        self._app_bg_job = None
        self._app_bg_active = False
        self._app_bg_base_color = BG
        self._settings_window = None
        self._settings_canvas = None
        self._settings_theme_base = None
        self._settings_preview_theme = None
        self._settings_draft = None
        self._settings_return_after_bg = False
        self._settings_path_refresh = None
        self.profile_flag_photo = None
        self.profile_team_photo = None
        self.profile_team_name = ""
        self.profile_team_short_name = ""
        self._team_url = ""
        self._team_pending = ""
        self._team_target = ""
        self._team_last_attempt = 0.0
        self._team_hitbox: Optional[Tuple[int, int, int, int]] = None
        self._team_tip_anchor: Tuple[int, int] = (0, 0)
        self._team_tip_text = ""
        self._team_tip_fill = TEXT
        self._team_hover_job = None
        self._team_tip_visible = False
        self._profile_cover_drag = None
        self.profile_name_photo = None
        self.profile_username = ""
        self.profile_user_id = ""
        self._name_hitbox = None
        self.profile_country_code = ""
        self._profile_fetch_user = ""
        self._beatmap_bg_cache: Dict[str, Optional[object]] = {}
        self._tempo_cache: Dict[str, Optional[Dict[str, object]]] = {}
        self._embedded_replay_cache: Dict[tuple, Optional[Dict[str, object]]] = {}
        self._map_pp_windows: Dict[str, tk.Toplevel] = {}
        self._map_score_selection: Dict[str, str] = {}
        self._highlighted_map_md5 = ""
        self._header_pulse_count = 0
        self._pp_map_running: set = set()
        self._replay_lookup_running = False
        self._replay_import_running = False
        self._replays_imported = False
        self._top_maps_cache: Optional[List[Dict[str, object]]] = None
        self._top_maps_fetched_at = 0.0
        self._top_maps_retry_at = 0.0
        self._top_maps_loading = False
        self._top_maps_user_id = ""
        self._top_maps_profile_user = ""
        self._top_map_md5: Dict[str, str] = {}
        self.top_source_var: Optional[tk.StringVar] = None
        self._avatar_url = ""
        self._cover_url = ""
        self._flag_code = ""
        self._avatar_pending = ""
        self._cover_pending = ""
        self._flag_pending = ""
        self._avatar_target = ""
        self._cover_target = ""
        self._flag_target = ""
        self._avatar_last_attempt = 0.0
        self._cover_last_attempt = 0.0
        self._flag_last_attempt = 0.0
        self._drag_tab: Optional[str] = None
        self.live_started = False
        self._live_retry_job = None
        self._live_retry_count = 0
        self.selected_day: Optional[str] = None
        self._session_stamp: Optional[tuple] = None
        self._current_map_md5 = ""
        self._day_details_dirty = True
        self._detail_day_loaded = ""
        self._loading_days = False

        self.target_od = float(self.config.target_od)
        self.quality_days = int(self.config.quality_days)
        self.quality_mode = str(self.config.quality_mode or "days")
        self.quality_reason_mode = str(
            self.config.quality_reason_mode or "misses"
        )
        self.chart_styles = {
            "hit": self.config.chart_style_hit,
            "acc": self.config.chart_style_acc,
            "ur": self.config.chart_style_ur,
        }
        self.month_styles = {
            "local": self.config.month_style_local,
            "official": self.config.month_style_official,
        }
        try:
            meta_target = self.db.get_meta("target_od", "")
            old_target = float(meta_target) if meta_target else 8.0
        except (TypeError, ValueError):
            old_target = 8.0
        self.db.set_meta("target_od", f"{self.target_od:g}")
        if abs(old_target - self.target_od) > 1e-9:
            self.db.reset_accuracy_od8()

        self.known_total = self.db.total_plays()
        self.known_stamp = self.db.get_meta("osu_db_stamp")
        self.had_data_at_start = self.known_total > 0
        self.first_result = True
        self.last_error_text = ""

        self.all_maps_data: List[Dict[str, object]] = []
        self.maps_mod_vars: Dict[str, tk.BooleanVar] = {}
        self.maps_mod_tiles: Dict[str, tk.Label] = {}
        self.maps_mod_photos: Dict[str, Tuple[object, object]] = {}
        self.maps_mods_popup: Optional[tk.Toplevel] = None
        self.maps_mods_button: Optional[ttk.Button] = None
        self.maps_mods_show_job: Optional[str] = None
        self.maps_mods_hide_job: Optional[str] = None
        self._maps_mods_ready = False
        self._maps_filter_key = None
        self._maps_filter_mask = 0
        self._maps_star_calc = None
        self._maps_star_dir = ""
        self._mod_stars_cache: Dict[Tuple[str, int], Optional[float]] = {}
        self.month_counts: Dict[str, int] = {}
        self.official_month_counts: Dict[str, int] = {}
        self.month_keys: List[str] = []
        self.quality_data: List[Dict[str, object]] = []
        self.quality_stats: Dict[str, object] = {}
        self.today_highlights: Dict[str, object] = {}
        self.sort_key = "plays"
        self.sort_desc = True
        self.day_sort_key = "date"
        self.day_sort_desc = True
        self.detail_sort_key = "plays"
        self.detail_sort_desc = True
        self.search_job: Optional[str] = None
        self.chart_job: Optional[str] = None
        self.quality_chart_job: Optional[str] = None
        self.chart_scrolled = False
        self.chart_layout: Optional[Tuple[float, float, float, float]] = None
        self._chart_canvas_size = (0, 0)

        self.root.bind("<Configure>", self._on_root_configure, add="+")
        self.root.bind("<Map>", self._on_root_map, add="+")
        self.root.bind("<Unmap>", self._on_root_unmap, add="+")
        self.root.bind("<Destroy>", self._on_root_destroy, add="+")
        self._apply_app_background_palette()
        self._build_style()
        self._build_ui()
        self._center_window()
        self._refresh_all()
        self._setup_app_background()

        if not self.dir_override_used and not self.config.dir_prompt_done:
            self._startup_dir_prompt()

        self._start_worker()
        self._start_live()
        self._start_online()
        try:
            self.root.after(15 * 60 * 1000, self._backup_tick)
        except tk.TclError:
            pass
        self._refresh_profile_target()
        self._session_stamp = (
            self.db.session_stamp(),
            self.db.today_plays_stamp(date.today().isoformat()),
        )
        self._current_map_md5 = ""
        self.root.after(2500, self._poll_sessions)

        if not self.osu_dir:
            self._set_status("Папка osu! не найдена — нажми «Папка osu!» вверху")
        else:
            self._set_status("Читаю историю osu!…")

        self.root.protocol("WM_DELETE_WINDOW", self._on_close)
        self.root.bind_all("<Button-1>", self._on_root_click, add="+")
        self.root.bind_all("<FocusOut>", self._on_root_focus_out, add="+")
        self.root.after(300, self._drain_queue)
        self.root.after(400, self._check_show_request)
        self._log_system_info(time.perf_counter() - init_t0)

    def _check_show_request(self) -> None:
        triggered = False
        try:
            if SHOW_REQUEST.exists():
                SHOW_REQUEST.unlink()
                triggered = True
        except OSError:
            pass
        if _SHOW_EVENT and os.name == "nt":
            try:
                import ctypes
                if ctypes.windll.kernel32.WaitForSingleObject(_SHOW_EVENT, 0) == 0:
                    triggered = True
            except Exception:
                pass
        if triggered:
            self._show_from_tray()
        if (
            self.osu_dir
            and self._live_retry_job is None
            and (
                self.session_monitor is None
                or not self.session_monitor.is_alive()
            )
        ):
            self._try_start_live()
        try:
            self.root.after(500, self._check_show_request)
        except tk.TclError:
            pass


    @staticmethod
    def _system_cpu_name() -> str:
        import platform
        cpu_name = platform.processor() or "unknown"
        if os.name == "nt":
            try:
                import winreg
                with winreg.OpenKey(
                    winreg.HKEY_LOCAL_MACHINE,
                    r"HARDWARE\DESCRIPTION\System\CentralProcessor\0",
                ) as key:
                    val, _ = winreg.QueryValueEx(key, "ProcessorNameString")
                    if str(val).strip():
                        return " ".join(str(val).split())
            except OSError:
                pass
        return cpu_name

    @staticmethod
    def _system_ram_text() -> str:
        if os.name != "nt":
            return "неизвестно"
        try:
            import ctypes

            class _MemStatus(ctypes.Structure):
                _fields_ = [
                    ("dwLength", ctypes.c_ulong),
                    ("dwMemoryLoad", ctypes.c_ulong),
                    ("ullTotalPhys", ctypes.c_ulonglong),
                    ("ullAvailPhys", ctypes.c_ulonglong),
                    ("ullTotalPageFile", ctypes.c_ulonglong),
                    ("ullAvailPageFile", ctypes.c_ulonglong),
                    ("ullTotalVirtual", ctypes.c_ulonglong),
                    ("ullAvailVirtual", ctypes.c_ulonglong),
                    ("ullAvailExtendedVirtual", ctypes.c_ulonglong),
                ]

            st = _MemStatus()
            st.dwLength = ctypes.sizeof(_MemStatus)
            if ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(st)):
                total_gb = st.ullTotalPhys / (1024 ** 3)
                avail_gb = st.ullAvailPhys / (1024 ** 3)
                return (
                    f"{total_gb:.1f} ГБ (свободно {avail_gb:.1f} ГБ, "
                    f"занято {st.dwMemoryLoad}%)"
                )
        except Exception:
            pass
        return "неизвестно"

    def _log_system_info(self, init_sec: float) -> None:
        import platform
        cpu_name = self._system_cpu_name()
        ram_text = self._system_ram_text()
        try:
            scr_w = self.root.winfo_screenwidth()
            scr_h = self.root.winfo_screenheight()
            screen_text = f"{scr_w}x{scr_h}"
        except tk.TclError:
            screen_text = "unknown"
        try:
            db_mb = (
                self.db_path.stat().st_size / (1024 * 1024)
                if self.db_path.is_file()
                else 0.0
            )
        except OSError:
            db_mb = 0.0
        try:
            summary = self.db.summary()
            db_stats = (
                f"игр: {int(summary.get('total_plays') or 0)}, "
                f"карт: {int(summary.get('total_maps') or 0)}, "
                f"дней: {int(summary.get('total_days') or 0)}"
            )
        except Exception:
            db_stats = "недоступна"
        try:
            import diary_sync
            native_text = "diary_core.dll" if diary_sync.NATIVE_BACKEND else "Python fallback"
        except Exception:
            native_text = "неизвестно"
        mode = "exe" if getattr(sys, "frozen", False) else "script"
        lines = [
            f"Запуск {APP_NAME} v{APP_VERSION} ({mode}, PID {os.getpid()}) за {init_sec:.3f} с",
            f"Система: {platform.platform()} | {platform.machine()} | Python {platform.python_version()}",
            f"CPU: {cpu_name} ({os.cpu_count() or '?'} потоков) | RAM: {ram_text} | Экран: {screen_text}",
            (
                f"Конфиг: тема={self.config.theme}, масштаб={self.config.font_scale}%, "
                f"язык={self.config.language}, трей={bool(self.config.minimize_to_tray)}, "
                f"игрок={self.osu_user or '—'}, сервер={getattr(self.config, 'osu_server_mode', 'bancho')}"
            ),
            (
                f"Данные: БД {db_mb:.2f} МБ ({db_stats}), "
                f"osu!={'OK' if self.osu_dir else 'не найдена'}, "
                f"мониторинг={native_text}"
            ),
        ]
        append_log(LOG_PATH, "\n".join(lines))

    def _load_custom_font(self) -> None:
        if os.name != "nt":
            return
        for name in ("Comfortaa.ttf",):
            font_path = RESOURCE_DIR / "fonts" / name
            if not font_path.is_file():
                continue
            try:
                import ctypes
                ctypes.windll.gdi32.AddFontResourceExW(
                    str(font_path.resolve()), 0x10, 0
                )
            except Exception:
                pass

    def _cleanup_previous_build(self) -> None:
        if not getattr(sys, "frozen", False):
            return
        previous = APP_DIR / "osu!Diary.prev.exe"
        if not previous.is_file():
            return
        try:
            previous.unlink()
        except OSError:
            pass

    def _load_window_icon(self) -> None:
        source = APP_ICON
        if not source.is_file():
            return
        try:
            from PIL import Image, ImageOps, ImageTk
            image = Image.open(source).convert("RGBA")
            bbox = image.getbbox()
            if bbox:
                image = image.crop(bbox)
            image = ImageOps.fit(image, (64, 64), Image.LANCZOS)
            photo = ImageTk.PhotoImage(image)
            self.root.iconphoto(True, photo)
            self._window_icon_photo = photo
            logo = Image.open(source).convert("RGBA")
            bbox = logo.getbbox()
            if bbox:
                logo = logo.crop(bbox)
            self._header_icon_image = logo
        except Exception:
            try:
                photo = tk.PhotoImage(file=str(source))
                self.root.iconphoto(True, photo)
                self._window_icon_photo = photo
            except Exception:
                pass

    def _mod_icon_photo(
        self, icon_name: str, size: Tuple[int, int] = (58, 41), dim: bool = False
    ):
        try:
            from PIL import Image, ImageEnhance, ImageTk
            with Image.open(MOD_ICON_DIR / icon_name) as opened:
                image = opened.convert("RGBA").resize(size, Image.LANCZOS)
            if dim:
                image = ImageEnhance.Brightness(image).enhance(0.62)
                alpha = image.getchannel("A").point(
                    lambda value: int(value * 0.62)
                )
                image.putalpha(alpha)
            return ImageTk.PhotoImage(image)
        except Exception:
            return None

    def _server_icon_photo(self, key: str):
        cache = getattr(self, "_server_icon_cache", None)
        if cache is None:
            cache = {}
            self._server_icon_cache = cache
        if key in cache:
            return cache[key]
        path = SERVER_ICON_DIR / f"{key}.png"
        photo = None
        try:
            from PIL import Image, ImageTk
            with Image.open(path) as opened:
                image = opened.convert("RGBA")
                bbox = image.getbbox()
                if bbox:
                    image = image.crop(bbox)
                image.thumbnail((30, 30), Image.LANCZOS)
                canvas = Image.new("RGBA", (32, 32), (0, 0, 0, 0))
                canvas.alpha_composite(
                    image,
                    (
                        (32 - image.width) // 2,
                        (32 - image.height) // 2,
                    ),
                )
            photo = ImageTk.PhotoImage(canvas)
        except Exception:
            photo = None
        cache[key] = photo
        return photo

    def _apply_font_scale(self) -> None:
        scale = max(80, min(160, int(self.config.font_scale or 100)))
        try:
            self.root.tk.call(
                "tk", "scaling", self._base_tk_scaling * scale / 100.0
            )
        except tk.TclError:
            pass

    def _build_style(self) -> None:
        style = ttk.Style()
        dark = theme_is_dark(self.config.theme)
        themes = ("clam",)
        for theme in themes:
            try:
                style.theme_use(theme)
                break
            except tk.TclError:
                continue


        row_font = tkfont.Font(family="Segoe UI", size=9)
        row_height = max(23, int(row_font.metrics("linespace")) + 8)

        style.configure(".", font=("Segoe UI", 9))
        style.configure(".", background=BG, foreground=TEXT)
        style.configure(
            "Treeview",
            background=CARD,
            fieldbackground=CARD,
            foreground=TEXT,
            rowheight=row_height,
            borderwidth=0,
        )
        style.map(
            "Treeview",
            background=[("selected", SELECT_BG)],
            foreground=[("selected", TEXT)],
        )
        style.configure(
            "Days.Treeview",
            background=CARD, fieldbackground=CARD, foreground=TEXT,
            rowheight=row_height, borderwidth=0,
            bordercolor=CARD, lightcolor=CARD, darkcolor=CARD,
        )
        style.map(
            "Days.Treeview",
            background=[("selected", SELECT_BG)],
            foreground=[("selected", TEXT)],
        )
        style.configure(
            "Treeview.Heading",
            background=DARK_SOFT if dark else CARD,
            foreground=TEXT,
            font=("Segoe UI Semibold", 9),
            padding=(6, 6),
            borderwidth=0,
        )
        style.map(
            "Treeview.Heading",
            background=[("active", BORDER)],
        )
        tab_strip_bg = BG
        style.configure(
            "TNotebook", background=tab_strip_bg, borderwidth=0,
            padding=(-2, -2, -2, -2),
        )
        style.configure(
            "TNotebook",
            bordercolor=BG, lightcolor=BG,
            darkcolor=BG, focuscolor=BG,
        )
        style.configure(
            "TNotebook.client",
            background=BG, bordercolor=BG, borderwidth=0,
            lightcolor=BG, darkcolor=BG,
        )
        style.configure(
            "TNotebook.focus", focuscolor=BG, focusthickness=0,
        )
        tab_face = TAB_BG
        tab_light = TAB_BG
        tab_dark = TAB_BG
        tab_border = TAB_BG
        tab_selected_border = TAB_SELECTED
        style.configure(
            "TNotebook.Tab",
            padding=(16, 8),
            font=("Segoe UI", 9),
            background=tab_face,
            foreground=MUTED,
            borderwidth=0,
            relief="flat",
            shiftrelief=0,
            lightcolor=tab_light,
            darkcolor=tab_dark,
            bordercolor=tab_border,
        )
        style.map(
            "TNotebook.Tab",
            background=[("selected", TAB_SELECTED)],
            foreground=[("selected", TEXT)],
            lightcolor=[
                ("selected", tab_selected_border),
                ("active", tab_light),
                ("!selected", tab_light),
            ],
            darkcolor=[
                ("selected", tab_selected_border),
                ("!selected", tab_dark),
            ],
            bordercolor=[
                ("selected", tab_selected_border),
                ("active", tab_border),
                ("!selected", tab_border),
            ],
            padding=[
                ("selected", (16, 8)),
                ("active", (16, 8)),
            ],
        )
        style.configure(
            "TNotebook.Tab", lightcolor=tab_light, darkcolor=tab_dark,
            bordercolor=tab_border, relief="flat", shiftrelief=0,
        )
        style.layout("TNotebook.Tab", [])
        style.configure(
            "TCheckbutton", background=CARD, foreground=TEXT,
            font=("Segoe UI", 9),
            indicatorbackground=CARD, indicatorforeground=TEXT,
            upperbordercolor=BORDER, lowerbordercolor=BORDER,
        )
        style.map(
            "TCheckbutton",
            background=[("active", CARD)],
            indicatorbackground=[
                ("selected", SELECT_BG), ("active", CARD),
            ],
            indicatorforeground=[("selected", TEXT), ("active", TEXT)],
        )
        style.configure(
            "TButton", font=("Segoe UI", 9), padding=(8, 4),
        )
        button_bg = DARK_SOFT if dark else BORDER
        button_edge = DARK_SOFT if dark else BORDER
        button_active_bg = BUTTON_ACTIVE if dark else "#d2d2dc"
        button_active_fg = "#ffffff" if dark else TEXT
        style.configure(
            "TButton",
            background=button_bg, foreground=TEXT,
            borderwidth=0, relief="flat", padding=(10, 5),
            bordercolor=button_edge, lightcolor=button_edge,
            darkcolor=button_edge, focuscolor=button_edge,
        )
        style.map(
            "TButton",
            background=[
                ("pressed", PINK), ("active", button_active_bg),
            ],
            foreground=[
                ("pressed", BUTTON_TEXT), ("active", button_active_fg),
            ],
            bordercolor=[
                ("pressed", PINK), ("active", button_edge),
            ],
            lightcolor=[
                ("pressed", PINK), ("active", button_edge),
            ],
            darkcolor=[
                ("pressed", PINK), ("active", button_edge),
            ],
        )
        style.configure(
            "TMenubutton",
            background=CARD,
            foreground=TEXT,
            borderwidth=1,
            relief="flat",
            padding=(8, 4),
            bordercolor=BORDER,
            lightcolor=CARD,
            darkcolor=CARD,
            focuscolor=CARD,
            arrowcolor=TEXT,
        )
        style.map(
            "TMenubutton",
            background=[
                ("pressed", BORDER), ("active", DARK_SOFT),
            ],
            foreground=[
                ("pressed", TEXT), ("active", TEXT),
            ],
            bordercolor=[
                ("pressed", PINK), ("active", BORDER),
            ],
            lightcolor=[
                ("pressed", BORDER), ("active", DARK_SOFT),
            ],
            darkcolor=[
                ("pressed", BORDER), ("active", DARK_SOFT),
            ],
            focuscolor=[("active", CARD)],
        )
        style.configure("TEntry", padding=4)
        style.configure("TCombobox", padding=4)
        style.configure(
            "TEntry", fieldbackground=CARD, foreground=TEXT,
            insertcolor=TEXT, bordercolor=BORDER,
            lightcolor=CARD, darkcolor=CARD,
        )
        style.map(
            "TEntry",
            fieldbackground=[
                ("disabled", CARD), ("!disabled", CARD),
            ],
            foreground=[
                ("disabled", MUTED), ("!disabled", TEXT),
            ],
        )
        style.configure(
            "TCombobox", fieldbackground=CARD, background=CARD,
            foreground=TEXT, arrowcolor=TEXT, bordercolor=BORDER,
            lightcolor=CARD, darkcolor=CARD,
            selectbackground=SELECT_BG, selectforeground=TEXT,
        )
        style.map(
            "TCombobox",
            fieldbackground=[
                ("readonly", CARD), ("!readonly", CARD),
                ("disabled", CARD),
            ],
            background=[
                ("readonly", CARD), ("active", BORDER),
                ("disabled", CARD),
            ],
            foreground=[
                ("readonly", TEXT), ("disabled", MUTED),
                ("!disabled", TEXT),
            ],
            arrowcolor=[("readonly", TEXT)],
            selectbackground=[("readonly", SELECT_BG)],
            selectforeground=[("readonly", TEXT)],
        )
        style.configure(
            "TSpinbox", fieldbackground=CARD, background=CARD,
            foreground=TEXT, arrowcolor=TEXT, insertcolor=TEXT,
            bordercolor=BORDER, lightcolor=CARD, darkcolor=CARD,
        )
        style.map(
            "TSpinbox",
            fieldbackground=[
                ("disabled", CARD), ("readonly", CARD),
                ("!disabled", CARD),
            ],
            foreground=[
                ("disabled", MUTED), ("!disabled", TEXT),
            ],
            background=[
                ("active", BORDER), ("!active", CARD),
            ],
            insertcolor=[("!disabled", TEXT)],
        )

        scroll_bg = DARK_SOFT if dark else BORDER
        style.configure(
            "TScrollbar", background=scroll_bg, troughcolor=CARD,
            arrowcolor=MUTED, bordercolor=CARD,
            lightcolor=scroll_bg, darkcolor=scroll_bg,
            borderwidth=0,
        )
        style.configure(
            "Vertical.TScrollbar", background=scroll_bg, troughcolor=CARD,
            arrowcolor=MUTED, bordercolor=CARD,
            lightcolor=scroll_bg, darkcolor=scroll_bg,
            borderwidth=0,
        )
        style.configure(
            "Horizontal.TScrollbar", background=scroll_bg,
            troughcolor=CARD, arrowcolor=MUTED, bordercolor=CARD,
            lightcolor=scroll_bg, darkcolor=scroll_bg,
            borderwidth=0,
        )
        style.map(
            "TScrollbar",
            background=[("active", BORDER), ("pressed", BORDER)],
        )
        tree_edge = BORDER if dark else CARD
        style.configure(
            "Treeview", bordercolor=tree_edge,
            lightcolor=tree_edge, darkcolor=tree_edge,
        )
        style.configure(
            "Treeview.Heading", bordercolor=tree_edge,
            lightcolor=DARK_SOFT if dark else CARD,
            darkcolor=DARK_SOFT if dark else CARD,
        )
        style.configure(
            "TPanedwindow", background=BG,
            lightcolor=BG, darkcolor=BG,
        )
        self.root.option_add("*TCombobox*Listbox.background", CARD)
        self.root.option_add("*TCombobox*Listbox.foreground", TEXT)
        self.root.option_add(
            "*TCombobox*Listbox.selectBackground", SELECT_BG
        )
        self.root.option_add(
            "*TCombobox*Listbox.selectForeground", TEXT
        )
        style.configure("TFrame", background=BG)
        style.configure("TPanedwindow", background=BG)

    def _walk_widgets(self, widget):
        yield widget
        for child in widget.winfo_children():
            yield from self._walk_widgets(child)

    def _dialog_parent(self, parent=None):
        if parent is not None:
            try:
                if parent.winfo_exists():
                    return parent
            except tk.TclError:
                pass
        win = getattr(self, "_settings_window", None)
        if win is not None:
            try:
                if win.winfo_exists():
                    return win
            except tk.TclError:
                pass
        return self.root

    def _reopen_settings(self) -> None:
        if getattr(self, "_settings_window", None) is not None:
            return
        self._open_settings()

    def _preview_settings_theme(
        self, new_theme: str, draft: Optional[Dict[str, object]] = None
    ) -> None:
        window = getattr(self, "_settings_window", None)
        if window is None:
            return
        if draft is not None:
            self._settings_draft = dict(draft)
        self._settings_preview_theme = new_theme
        self.config.theme = new_theme
        self._settings_window = None
        self._settings_canvas = None
        self._settings_path_refresh = None
        try:
            window.destroy()
        except tk.TclError:
            pass
        self._rebuild_ui()
        self.root.after(40, self._reopen_settings)

    def _rebuild_ui(self) -> None:
        self._settings_window = None
        self._settings_canvas = None
        self._settings_path_refresh = None
        if self._settings_draft is None:
            self._settings_theme_base = None
            self._settings_preview_theme = None
        selected_key = None
        try:
            selected_widget = self.notebook.select()
            selected_key = next(
                (
                    key for widget, key in self.tab_key_by_widget.items()
                    if str(widget) == str(selected_widget)
                ),
                None,
            )
        except (AttributeError, tk.TclError):
            selected_key = None
        for popup in list(_DARK_POPUPS):
            popup.close()
        self._quality_filters_popup = None
        for attr in ("chart_job", "quality_chart_job", "search_job"):
            job = getattr(self, attr, None)
            if job:
                try:
                    self.root.after_cancel(job)
                except tk.TclError:
                    pass
            setattr(self, attr, None)
        self._destroy_app_background()
        for child in list(self.root.winfo_children()):
            child.destroy()
        self.path_label = None
        self.profile_avatar_photo = None
        self._avatar_url = ""
        self._profile_canvas_size = (0, 0)
        self.chart_scrolled = False
        self.chart_layout = None
        self._drag_tab = None
        apply_palette(resolve_theme(self.config.theme))
        self._apply_app_background_palette()
        self._apply_font_scale()
        self._build_style()
        self._build_ui()
        if selected_key:
            for widget, key in self.tab_key_by_widget.items():
                if key == selected_key:
                    try:
                        self.notebook.select(widget)
                    except tk.TclError:
                        pass
                    break
        self.root.update_idletasks()
        self._refresh_all()
        self._setup_app_background()

    def _center_window(self) -> None:
        self.root.update_idletasks()
        screen_w = self.root.winfo_screenwidth()
        screen_h = self.root.winfo_screenheight()
        width = min(1240, max(1000, screen_w - 80))
        height = min(820, max(710, screen_h - 100))
        x = max(0, (screen_w - width) // 2)
        y = max(0, (screen_h - height) // 2 - 20)
        self.root.geometry(f"{width}x{height}+{x}+{y}")
        self.root.minsize(900, 640)

    def _header_button(self, parent: tk.Widget, text: str, command, primary: bool = False) -> tk.Button:
        bg = PINK if primary else DARK_SOFT
        fg = BUTTON_TEXT if primary else BUTTON_TEXT_ALT
        active_bg = "#ff8bc0" if primary else BUTTON_ACTIVE
        button = tk.Button(
            parent,
            text=text,
            command=command,
            bg=bg,
            fg=fg,
            activebackground=active_bg,
            activeforeground=fg,
            relief="flat",
            bd=0,
            padx=13,
            pady=6,
            cursor="hand2",
            font=("Segoe UI Semibold", 9),
        )
        button.pack(side="left", padx=4)
        return button

    def _on_header_icon_press(self, _event=None) -> None:
        self._header_pulse_count = int(getattr(self, "_header_pulse_count", 0)) + 1
        if self._header_pulse_count >= 20:
            self._header_pulse_count = 0
            self._emit_ui_chime()

    def _emit_ui_chime(self) -> None:
        if os.name != "nt":
            return

        def play() -> None:
            import base64
            import ctypes
            import tempfile
            tmp_path = None
            try:
                raw = base64.b64decode(UI_CHIME_B64)
                with tempfile.NamedTemporaryFile(suffix=".mp3", delete=False) as tf:
                    tf.write(raw)
                    tmp_path = tf.name
                mci = ctypes.windll.winmm.mciSendStringW
                alias = "osu_ui_chime"
                mci(f"close {alias}", None, 0, None)
                mci(f'open "{tmp_path}" type mpegvideo alias {alias}', None, 0, None)
                mci(f"play {alias} wait", None, 0, None)
                mci(f"close {alias}", None, 0, None)
            except Exception:
                pass
            finally:
                if tmp_path:
                    try:
                        os.unlink(tmp_path)
                    except OSError:
                        pass

        threading.Thread(
            target=play, name="osu-ui-chime", daemon=True
        ).start()

    def _on_header_configure(self, event=None) -> None:
        header = getattr(self, "_header_frame", None)
        title_box = getattr(self, "_header_title_box", None)
        buttons = getattr(self, "_header_buttons_frame", None)
        subtitle = getattr(self, "_header_subtitle_label", None)
        if not header or not title_box or not buttons or not subtitle:
            return
        if event is not None and getattr(event, "widget", None) is not header:
            return
        try:
            width = int(getattr(event, "width", 0) or header.winfo_width())
        except tk.TclError:
            return
        if width < 60:
            return
        btn_w = max(1, int(buttons.winfo_reqwidth()))
        short_w = max(1, int(getattr(self, "_header_short_width", 200)))
        sub_w = max(1, int(getattr(self, "_header_subtitle_width", 260)))
        show_sub = width >= short_w + sub_w + btn_w + 56
        mode = "full" if show_sub else "compact"
        if mode == getattr(self, "_header_layout_mode", None):
            return
        self._header_layout_mode = mode
        if show_sub:
            if not subtitle.winfo_manager():
                subtitle.pack(side="left")
        else:
            if subtitle.winfo_manager():
                subtitle.pack_forget()
        if getattr(self, "_app_bg_active", False):
            self._schedule_app_background(delay=5)

    def _build_ui(self) -> None:
        self.root.title(f"{APP_NAME} v{APP_VERSION}")
        self.root.configure(bg=BG)

        bg_active = bool(getattr(self, "_app_bg_active", False))
        header_bg = BG if bg_active else DARK
        subtitle_fg = (
            TEXT if (bg_active and not self._app_background_is_dark())
            else "#ffffff"
        )
        header = tk.Frame(self.root, bg=header_bg)
        header.pack(fill="x")
        self._header_frame = header
        self._header_layout_mode = None

        title_box = tk.Frame(header, bg=header_bg)
        title_box.pack(side="left", padx=16, pady=8)
        self._header_title_box = title_box

        title_line = tk.Frame(title_box, bg=header_bg)
        tk.Label(
            title_line, text=APP_NAME, bg=header_bg, fg=PINK,
            font=("Comfortaa SemiBold", 18),
        ).pack(side="left")
        subtitle_label = tk.Label(
            title_line, text=" — tracking your statistics",
            bg=header_bg, fg=subtitle_fg, font=("Comfortaa", 18),
        )
        subtitle_label.pack(side="left")
        self._header_subtitle_label = subtitle_label

        self.root.update_idletasks()
        title_font = tkfont.Font(family="Comfortaa SemiBold", size=18)
        icon_height = max(
            40, int(round(title_font.metrics("linespace") * 1.45))
        )
        if self._header_icon_image is not None:
            try:
                from PIL import Image, ImageTk
                logo = self._header_icon_image.copy()
                logo.thumbnail((icon_height, icon_height), Image.LANCZOS)
                self._header_icon_photo = ImageTk.PhotoImage(logo)
                logo_lbl = tk.Label(
                    title_box, image=self._header_icon_photo,
                    bg=header_bg, bd=0,
                )
                if bg_active:
                    logo_lbl._bg_overlay_rgba = logo.convert("RGBA")
                logo_lbl.bind("<Button-1>", self._on_header_icon_press, add="+")
                logo_lbl.grid(row=0, column=0, sticky="w", padx=(0, 10))
                title_line.grid(row=0, column=1, sticky="w")
            except Exception:
                self._header_icon_photo = None
        if not title_line.winfo_manager():
            title_line.grid(row=0, column=0, sticky="w")

        buttons = tk.Frame(header, bg=header_bg)
        buttons.pack(side="right", padx=16)
        self._header_buttons_frame = buttons
        self._header_button(buttons, "Обновить", self._request_sync, primary=True)
        self._header_button(buttons, "Экспорт CSV", self._export_csv)
        self._header_button(buttons, "Настройки", self._open_settings)
        self._header_button(buttons, "Папка osu!", self._open_osu_folder)

        self.root.update_idletasks()
        self._header_subtitle_width = max(
            1, subtitle_label.winfo_reqwidth()
        )
        self._header_short_width = max(
            1, title_box.winfo_reqwidth() - self._header_subtitle_width
        )
        header.bind("<Configure>", self._on_header_configure, add="+")
        if bg_active:
            tk.Frame(self.root, bg=BORDER, height=1).pack(fill="x")

        self.tab_bar = tk.Frame(self.root, bg=BG)
        self.tab_bar.pack(fill="x", padx=12, pady=(10, 0))
        self.tab_buttons_row = tk.Frame(self.tab_bar, bg=BG)
        self.tab_buttons_row.pack(fill="x")
        self.tab_line = tk.Frame(self.tab_bar, bg=BORDER, height=1)
        self.tab_line.pack(fill="x")
        self.tab_buttons: Dict[tk.Widget, tk.Label] = {}

        self.notebook = ttk.Notebook(self.root)
        self.notebook.pack(fill="both", expand=True, padx=12, pady=(0, 4))

        self.tab_days = tk.Frame(self.notebook, bg=BG)
        self.tab_maps = tk.Frame(self.notebook, bg=BG)
        self.tab_summary = tk.Frame(self.notebook, bg=BG)
        self.tab_quality = tk.Frame(self.notebook, bg=BG)
        tab_labels = (
            (self.tab_days, i18n.tr("По дням")),
            (self.tab_maps, i18n.tr("Все карты")),
            (self.tab_summary, i18n.tr("Сводка")),
            (self.tab_quality, i18n.tr("Качество")),
        )
        label_width = max(len(label) for _, label in tab_labels)
        tab_label_by_widget = {widget: label for widget, label in tab_labels}
        for widget, label in tab_labels:
            self.notebook.add(widget, text=label)
        self.tab_key_by_widget = {
            self.tab_days: "days",
            self.tab_maps: "maps",
            self.tab_summary: "summary",
            self.tab_quality: "quality",
        }
        self._apply_tab_order()
        for tab_id in self.notebook.tabs():
            widget = self.notebook.nametowidget(tab_id)
            label = tab_label_by_widget.get(widget, "")
            button = tk.Label(
                self.tab_buttons_row,
                text=label,
                bg=TAB_BG, fg=MUTED,
                font=("Segoe UI", 9),
                width=label_width + 4,
                pady=8, cursor="hand2",
            )
            button.pack(side="left")
            button.bind(
                "<Button-1>",
                lambda _event, w=widget: self._select_tab_widget(w),
            )
            button.bind(
                "<Enter>",
                lambda _event, w=widget, b=button: (
                    b.configure(fg=TEXT)
                    if str(w) != str(self.notebook.select())
                    else None
                ),
            )
            button.bind(
                "<Leave>",
                lambda _event, w=widget, b=button: (
                    b.configure(fg=MUTED)
                    if str(w) != str(self.notebook.select())
                    else None
                ),
            )
            self.tab_buttons[widget] = button
        self.notebook.bind(
            "<<NotebookTabChanged>>", self._on_tab_changed, add="+"
        )

        self._build_days_tab()
        self._build_maps_tab()
        self._build_summary_tab()
        self._build_quality_tab()
        self._build_footer()
        if self._app_bg_active:
            self._flatten_background_frames()
        self.notebook.select(self.tab_maps)
        self._update_tab_buttons()

    def _flatten_background_frames(self, widget=None) -> None:
        if widget is None:
            widget = self.root
        for child in widget.winfo_children():
            try:
                if isinstance(child, tk.Frame):
                    thickness = int(child.cget("highlightthickness"))
                    color = str(child.cget("highlightbackground"))
                    if thickness > 0 and color.lower() == BORDER.lower():
                        child.configure(highlightthickness=0)
            except (tk.TclError, ValueError):
                pass
            self._flatten_background_frames(child)

    def _tab_index_at(self, x: int, y: int) -> Optional[int]:
        try:
            return int(self.notebook.index(f"@{x},{y}"))
        except (tk.TclError, ValueError):
            return None

    def _apply_tab_order(self) -> None:
        raw = self.db.get_meta("tab_order", "")
        if not raw:
            raw = str(self.config.tab_order or "")
        widgets = {key: widget for widget, key in self.tab_key_by_widget.items()}
        ordered: List[str] = []
        seen = set()
        for key in (part.strip() for part in raw.split(",")):
            if key in widgets and key not in seen:
                ordered.append(key)
                seen.add(key)
        for key in DEFAULT_TAB_ORDER:
            if key in widgets and key not in seen:
                ordered.append(key)
                seen.add(key)
        for key in ordered:
            widget = widgets[key]
            text = self.notebook.tab(widget, "text")
            self.notebook.insert("end", widget, text=text)

    def _save_tab_order(self) -> None:
        widgets = {
            str(widget): key for widget, key in self.tab_key_by_widget.items()
        }
        order = [
            widgets[widget] for widget in self.notebook.tabs()
            if widget in widgets
        ]
        order_text = ",".join(order)
        self.db.set_meta("tab_order", order_text)
        self.config.tab_order = order_text
        self.config.data["tab_order"] = order_text
        try:
            save_config(self.config_path, self.config)
        except OSError:
            pass

    def _on_tab_press(self, event) -> Optional[str]:
        index = self._tab_index_at(event.x, event.y)
        if index is None:
            self._drag_tab = None
            return None
        self._drag_tab = self.notebook.tabs()[index]
        return "break"

    def _on_tab_drag(self, event) -> Optional[str]:
        drag_tab = getattr(self, "_drag_tab", None)
        if not drag_tab:
            return None
        target = self._tab_index_at(event.x, event.y)
        if target is None:
            return "break"
        try:
            current = self.notebook.index(drag_tab)
        except tk.TclError:
            return "break"
        if target != current:
            text = self.notebook.tab(drag_tab, "text")
            self.notebook.insert(target, drag_tab, text=text)
            self.notebook.select(drag_tab)
        return "break"

    def _on_tab_release(self, event) -> Optional[str]:
        drag_tab = getattr(self, "_drag_tab", None)
        self._drag_tab = None
        if drag_tab:
            try:
                self.notebook.select(drag_tab)
            except tk.TclError:
                pass
            self._save_tab_order()
            return "break"
        return None

    def _days_tab_active(self) -> bool:
        try:
            return self.notebook.select() == str(self.tab_days)
        except (tk.TclError, AttributeError):
            return False

    def _select_tab_widget(self, widget) -> None:
        t0 = time.perf_counter()
        try:
            if str(self.notebook.select()) == str(widget):
                return
            self.notebook.select(widget)
            self.root.update_idletasks()
            dt = time.perf_counter() - t0
            btn = getattr(self, "tab_buttons", {}).get(widget)
            tab_name = str(btn.cget("text")).strip() if btn is not None else str(widget)
            append_log(LOG_PATH, f"Вкладка «{tab_name}» открыта за {dt:.4f} с")
        except tk.TclError:
            self._update_tab_buttons()

    def _update_tab_buttons(self) -> None:
        buttons = getattr(self, "tab_buttons", None)
        if not buttons:
            return
        try:
            selected = str(self.notebook.select())
        except tk.TclError:
            return
        for widget, button in buttons.items():
            active = str(widget) == selected
            try:
                button.configure(
                    bg=TAB_SELECTED if active else TAB_BG,
                    fg=TEXT if active else MUTED,
                )
            except tk.TclError:
                pass

    def _on_tab_changed(self, event=None) -> None:
        self._update_tab_buttons()
        if getattr(self, "_app_bg_active", False):
            self._schedule_app_background(delay=1)
        if not self._days_tab_active():
            return
        if self._day_details_dirty and self.selected_day:
            target_day = self.selected_day
            self.root.after_idle(
                lambda d=target_day: (
                    self._load_day_details(d)
                    if self._days_tab_active()
                    and self._day_details_dirty
                    and self.selected_day == d
                    else None
                )
            )

    def _build_footer(self) -> None:
        footer_bg = CARD
        footer_fg = TEXT
        footer = tk.Frame(self.root, bg=footer_bg)
        footer.pack(fill="x", pady=(5, 0))
        self.status_var = tk.StringVar(value="Запуск…")
        self.status_label = tk.Label(
            footer, textvariable=self.status_var, bg=footer_bg, fg=footer_fg,
            font=("Segoe UI", 8), anchor="w",
        )
        self.status_label.pack(side="left", padx=(14, 0), pady=4)
        self.count_var = tk.StringVar(value="")
        tk.Label(
            footer, textvariable=self.count_var, bg=footer_bg, fg=footer_fg,
            font=("Segoe UI", 8), anchor="e",
        ).pack(side="right", padx=(0, 14), pady=4)


    def _build_days_tab(self) -> None:
        paned = tk.PanedWindow(
            self.tab_days,
            orient="horizontal",
            bg=BG,
            sashwidth=6,
            sashrelief="flat",
            opaqueresize=False,
            showhandle=False,
            bd=0,
        )
        paned.pack(fill="both", expand=True, pady=(8, 0))
        self.days_paned = paned

        left = tk.Frame(paned, bg=BG)
        right = tk.Frame(paned, bg=BG)
        paned.add(left, stretch="never", minsize=300, width=365)
        paned.add(right, stretch="always", minsize=400)

        head_bg = BG
        head_left = tk.Frame(left, bg=head_bg)
        head_left.pack(fill="x", pady=(0, 6))
        tk.Label(
            head_left, text="Дни", bg=head_bg,
            fg=TEXT, font=("Segoe UI Semibold", 12),
        ).pack(side="left")
        self.days_hint = tk.Label(
            head_left, text="", bg=head_bg,
            fg=MUTED, font=("Segoe UI", 8),
        )
        self.days_hint.pack(side="right")

        days_card = tk.Frame(
            left, bg=CARD, highlightbackground=BORDER,
            highlightthickness=1,
        )
        days_card.pack(fill="both", expand=True)
        days_card.rowconfigure(0, weight=1)
        days_card.columnconfigure(0, weight=1)

        self.days_tree = ttk.Treeview(
            days_card,
            columns=("date", "plays", "maps", "sessions", "elo"),
            show="headings",
            selectmode="browse",
            style="Days.Treeview",
        )
        self.days_tree.heading("date", text="Дата", command=lambda: self._sort_days("date"))
        self.days_tree.heading("plays", text="Игр", command=lambda: self._sort_days("plays"))
        self.days_tree.heading("maps", text="Карт", command=lambda: self._sort_days("maps"))
        self.days_tree.heading("sessions", text="Сес.", command=lambda: self._sort_days("sessions"))
        self.days_tree.heading("elo", text="Эло", command=lambda: self._sort_days("elo"))
        self.days_tree.column("date", width=160, minwidth=80, stretch=False, anchor="w")
        self.days_tree.column("plays", width=48, minwidth=28, stretch=False, anchor="center")
        self.days_tree.column("maps", width=48, minwidth=28, stretch=False, anchor="center")
        self.days_tree.column("sessions", width=54, minwidth=30, stretch=False, anchor="center")
        self.days_tree.column("elo", width=82, minwidth=56, stretch=False, anchor="center")
        self._days_column_weights = {
            "date": 0.42,
            "plays": 0.125,
            "maps": 0.125,
            "sessions": 0.125,
            "elo": 0.205,
        }
        self._days_columns_width = 0
        self.days_tree.bind(
            "<Configure>", self._resize_days_columns, add="+"
        )
        self.days_tree.grid(row=0, column=0, sticky="nsew")
        days_scroll = ttk.Scrollbar(days_card, orient="vertical", command=self.days_tree.yview)
        days_scroll.grid(row=0, column=1, sticky="ns")
        _attach_autohide_scrollbar(self.days_tree, days_scroll, "vertical")

        self.days_tree.tag_configure("odd", background=ROW_ODD)
        self.days_tree.tag_configure("today", background=ROW_TODAY)
        self.days_tree.bind("<<TreeviewSelect>>", self._on_day_selected)

        head_bg = BG
        head_right = tk.Frame(right, bg=head_bg)
        head_right.pack(fill="x", pady=(0, 6))
        title_frame = tk.Frame(head_right, bg=head_bg)
        title_frame.pack(fill="x")
        self.day_title = tk.Label(
            title_frame, text="Выбери день", bg=head_bg, fg=TEXT,
            font=("Segoe UI Semibold", 12),
        )
        self.day_title.pack(anchor="w")
        self.day_sub = tk.Label(
            title_frame, text="", bg=head_bg, fg=MUTED,
            font=("Segoe UI", 8),
        )
        self.day_sub.pack(anchor="w")
        self.day_metrics = tk.Label(
            title_frame, text="", bg=head_bg, fg=MUTED,
            font=("Segoe UI", 8),
        )
        self.day_metrics.pack(anchor="w")
        self.days_hint_label = tk.Label(
            head_right,
            text="✕ — незавершённые · двойной клик по карте — сводка",
            bg=head_bg, fg=MUTED, font=("Segoe UI", 8),
            anchor="w", justify="left",
        )
        self.days_hint_label.pack(anchor="w", pady=(2, 0))
        head_right.bind(
            "<Configure>", self._on_day_header_configure, add="+"
        )

        detail_card = tk.Frame(
            right, bg=CARD, highlightbackground=BORDER,
            highlightthickness=1,
        )
        detail_card.pack(fill="both", expand=True)
        detail_card.rowconfigure(0, weight=1)
        detail_card.columnconfigure(0, weight=1)

        self.detail_tree = ttk.Treeview(
            detail_card,
            columns=("plays", "miss", "map", "diff", "mods", "acc", "ur", "pp", "last"),
            show="headings",
            selectmode="browse",
        )
        self.detail_tree.heading("plays", text="Игр", command=lambda: self._sort_detail("plays"))
        self.detail_tree.heading("miss", text="Миссы", command=lambda: self._sort_detail("miss"))
        self.detail_tree.heading("map", text="Карта", command=lambda: self._sort_detail("map"))
        self.detail_tree.heading("diff", text="Сложность", command=lambda: self._sort_detail("diff"))
        self.detail_tree.heading("mods", text="Моды", command=lambda: self._sort_detail("mods"))
        self.detail_tree.heading("acc", text="Акк.", command=lambda: self._sort_detail("acc"))
        self.detail_tree.heading("ur", text="UR", command=lambda: self._sort_detail("ur"))
        self.detail_tree.heading("pp", text="PP", command=lambda: self._sort_detail("pp"))
        self.detail_tree.heading("last", text="Время", command=lambda: self._sort_detail("last"))
        self.detail_tree.column("plays", width=60, minwidth=52, stretch=False, anchor="center")
        self.detail_tree.column("miss", width=52, minwidth=46, stretch=False, anchor="center")
        self.detail_tree.column("map", width=250, minwidth=170, stretch=True, anchor="w")
        self.detail_tree.column("diff", width=135, minwidth=100, stretch=True, anchor="w")
        self.detail_tree.column("mods", width=85, minwidth=60, stretch=False, anchor="center")
        self.detail_tree.column("acc", width=55, minwidth=50, stretch=False, anchor="center")
        self.detail_tree.column("ur", width=45, minwidth=40, stretch=False, anchor="center")
        self.detail_tree.column("pp", width=55, minwidth=48, stretch=False, anchor="center")
        self.detail_tree.column("last", width=68, minwidth=60, stretch=False, anchor="center")
        self.detail_tree.grid(row=0, column=0, sticky="nsew")
        detail_scroll = ttk.Scrollbar(detail_card, orient="vertical", command=self.detail_tree.yview)
        detail_scroll.grid(row=0, column=1, sticky="ns")
        detail_hscroll = ttk.Scrollbar(
            detail_card, orient="horizontal", command=self.detail_tree.xview
        )
        detail_hscroll.grid(row=1, column=0, sticky="ew")
        _attach_autohide_scrollbar(self.detail_tree, detail_scroll, "vertical")
        _attach_autohide_scrollbar(
            self.detail_tree, detail_hscroll, "horizontal"
        )
        self.detail_tree.tag_configure("odd", background=ROW_ODD)
        self.detail_tree.tag_configure("failed", background=ROW_FAILED)
        self.detail_tree.tag_configure(
            "session", background=ROW_GROUP, foreground=MUTED
        )
        self.detail_tree.tag_configure(
            "session_active",
            background=ROW_GROUP,
            foreground=PINK,
            font=("Segoe UI Semibold", 9),
        )
        self.detail_tree.tag_configure(
            "group",
            background=ROW_GROUP,
            foreground=MUTED,
            font=("Segoe UI Semibold", 9),
        )
        self.detail_tree.tag_configure("session_now", foreground=PINK)
        self.detail_tree.bind("<Double-1>", self._open_selected_map_summary)

        self.detail_empty = tk.Label(
            detail_card,
            text="Здесь появятся карты за выбранный день",
            bg=CARD, fg=MUTED, font=("Segoe UI", 10),
        )
        self.detail_empty.place(relx=0.5, rely=0.5, anchor="center")

        self._days_sash_restored = False
        self.days_paned.bind(
            "<Configure>", self._on_days_paned_configure, add="+"
        )
        self.days_paned.bind(
            "<ButtonRelease-1>", self._save_days_sash, add="+"
        )

    def _on_day_header_configure(self, event=None) -> None:
        raw_width = int(getattr(event, "width", 0) or 0)
        if raw_width <= 0 or raw_width == getattr(
            self, "_day_header_width", None
        ):
            return
        self._day_header_width = raw_width
        width = max(220, raw_width - 4)
        for widget in (
            getattr(self, "day_sub", None),
            getattr(self, "day_metrics", None),
            getattr(self, "days_hint_label", None),
        ):
            if widget is None:
                continue
            try:
                widget.configure(wraplength=width)
            except tk.TclError:
                pass

    def _resize_days_columns(self, event=None) -> None:
        """Подгоняет колонки под ширину панели при перетаскивании саша."""
        if not hasattr(self, "days_tree"):
            return
        try:
            width = int(getattr(event, "width", 0) or 0)
            if width <= 0:
                width = int(self.days_tree.winfo_width())
        except (tk.TclError, ValueError):
            return
        available = width - 2
        if available <= 0 or available == self._days_columns_width:
            return
        self._days_columns_width = available
        mins = {
            "date": 80, "plays": 28, "maps": 28,
            "sessions": 30, "elo": 56,
        }
        widths = dict(mins)
        extra = available - sum(widths.values())
        if extra > 0:
            for column, weight in self._days_column_weights.items():
                widths[column] += int(extra * weight)
            widths["date"] += available - sum(widths.values())
        try:
            for column, value in widths.items():
                self.days_tree.column(column, width=value)
        except tk.TclError:
            pass

    def _on_days_paned_configure(self, event=None) -> None:
        if getattr(self, "_days_sash_restored", False):
            return
        try:
            if int(self.days_paned.winfo_width()) < 500:
                return
        except tk.TclError:
            return
        self._days_sash_restored = True
        self._restore_days_sash()

    def _restore_days_sash(self) -> None:
        if not hasattr(self, "days_paned"):
            return
        try:
            position = int(getattr(self.config, "days_sash", 365) or 365)
            width = int(self.days_paned.winfo_width())
            if width > 0:
                position = max(300, min(position, width - 400))
            self.days_paned.sash_place(0, position, 0)
        except (tk.TclError, ValueError):
            pass

    def _save_days_sash(self, event=None) -> None:
        try:
            position = int(self.days_paned.sash_coord(0)[0])
        except (tk.TclError, ValueError):
            return
        if position <= 0:
            return
        self.config.days_sash = position
        self.config.data["days_sash"] = position
        try:
            save_config(self.config_path, self.config)
        except OSError:
            pass


    def _build_maps_tab(self) -> None:
        head_bg = BG
        top = tk.Frame(self.tab_maps, bg=head_bg)
        top.pack(fill="x", pady=(8, 8))

        tk.Label(
            top, text="Все карты", bg=head_bg, fg=TEXT,
            font=("Segoe UI Semibold", 12),
        ).pack(side="left")
        self.maps_count_var = tk.StringVar(value="")
        tk.Label(
            top, textvariable=self.maps_count_var, bg=head_bg, fg=MUTED,
            font=("Segoe UI", 8),
        ).pack(side="left", padx=10)
        tk.Label(
            top, text="двойной клик по карте — сводка", bg=head_bg, fg=MUTED,
            font=("Segoe UI", 8),
        ).pack(side="left")

        search_box = tk.Frame(top, bg=head_bg)
        search_box.pack(side="right")
        tk.Label(
            search_box, text="Поиск:", bg=head_bg, fg=MUTED, font=("Segoe UI", 8),
        ).pack(side="left", padx=(0, 4))
        self.search_var = tk.StringVar()
        search_entry = ttk.Entry(search_box, textvariable=self.search_var, width=34)
        search_entry.pack(side="left")
        search_entry.bind("<KeyRelease>", self._on_search_change)
        self.maps_mods_button = ttk.Button(
            search_box, text=i18n.tr("Моды") + " ▾",
            command=self._toggle_maps_mods_popup,
        )
        self.maps_mods_button.pack(side="left", padx=(6, 0))
        self.maps_mods_button.bind(
            "<Enter>", self._on_maps_mods_button_enter, add="+"
        )
        self.maps_mods_button.bind(
            "<Leave>", self._schedule_maps_mods_hide, add="+"
        )
        ttk.Button(search_box, text="Сброс", command=self._clear_search).pack(side="left", padx=(6, 0))

        popup = tk.Toplevel(self.root)
        popup.withdraw()
        popup.title("ModFilter")
        popup.overrideredirect(True)
        popup.configure(bg=BORDER)
        try:
            popup.attributes("-topmost", True)
        except tk.TclError:
            pass
        outer = tk.Frame(
            popup, bg=CARD, highlightbackground=BORDER,
            highlightthickness=1, bd=0,
        )
        outer.pack(fill="both", expand=True, padx=1, pady=1)
        mod_row = tk.Frame(outer, bg=CARD)
        mod_row.pack(padx=8, pady=8)
        for name, _bit, icon_name in MAPS_MOD_FILTERS:
            variable = tk.BooleanVar(value=False)
            self.maps_mod_vars[name] = variable
            self.maps_mod_photos[name] = (
                self._mod_icon_photo(icon_name, (40, 28), False),
                self._mod_icon_photo(icon_name, (40, 28), True),
            )
            tile = tk.Label(
                mod_row, image=self.maps_mod_photos[name][1],
                bg=CARD, bd=0, highlightthickness=0,
                padx=0, pady=0, cursor="hand2", takefocus=1,
            )
            tile.pack(side="top", pady=(0, 4))
            tile.bind(
                "<Button-1>",
                lambda _event, n=name: self._toggle_maps_mod(n),
            )
            tile.bind(
                "<Return>",
                lambda _event, n=name: self._toggle_maps_mod(n),
            )
            tile.bind(
                "<space>",
                lambda _event, n=name: self._toggle_maps_mod(n),
            )
            self.maps_mod_tiles[name] = tile
        self.maps_mod_vars["NC"] = tk.BooleanVar(value=False)
        self.maps_mod_photos["NC"] = (
            self._mod_icon_photo("nc.png", (40, 28), False),
            self._mod_icon_photo("nc.png", (40, 28), True),
        )
        def bind_hover(widget) -> None:
            widget.bind(
                "<Enter>", self._cancel_maps_mods_hide, add="+"
            )
            widget.bind(
                "<Leave>", self._schedule_maps_mods_hide, add="+"
            )
            for child in widget.winfo_children():
                bind_hover(child)

        bind_hover(popup)
        popup.update_idletasks()
        self._maps_mods_popup_size = (
            max(1, popup.winfo_reqwidth()),
            max(1, popup.winfo_reqheight()),
        )
        self.maps_mods_popup = popup
        self._maps_mods_ready = False
        try:
            self.root.after(120, self._enable_maps_mods_hover)
        except tk.TclError:
            pass
        if not getattr(self.root, "_maps_mods_bound", False):
            self.root.bind_all(
                "<Button-1>", self._maps_mods_outside_click, add="+"
            )
            self.root.bind_all(
                "<Escape>",
                lambda _event: self._hide_maps_mods_popup(),
                add="+",
            )
            self.root.bind(
                "<FocusOut>",
                self._on_maps_mods_root_focus_out,
                add="+",
            )
            self.root._maps_mods_bound = True
        self._update_maps_mods_button()

        card = tk.Frame(self.tab_maps, bg=CARD, highlightbackground=BORDER, highlightthickness=1)
        card.pack(fill="both", expand=True)
        card.rowconfigure(0, weight=1)
        card.columnconfigure(0, weight=1)

        self.maps_tree = ttk.Treeview(
            card,
            columns=("plays", "days", "map", "diff", "acc", "pp", "first", "last"),
            show="headings",
            selectmode="browse",
        )
        headings = {
            "plays": "Игр",
            "days": "Дней",
            "map": "Карта",
            "diff": "Сложность",
            "acc": "Акк.",
            "pp": "PP",
            "first": "Первый раз",
            "last": "Последний раз",
        }
        for column, text in headings.items():
            self.maps_tree.heading(column, text=text, command=lambda c=column: self._sort_all_maps(c))
        self.maps_tree.column("plays", width=52, minwidth=46, stretch=False, anchor="center")
        self.maps_tree.column("days", width=52, minwidth=46, stretch=False, anchor="center")
        self.maps_tree.column("map", width=330, minwidth=200, stretch=True, anchor="w")
        self.maps_tree.column("diff", width=215, minwidth=140, stretch=True, anchor="w")
        self.maps_tree.column("acc", width=60, minwidth=52, stretch=False, anchor="center")
        self.maps_tree.column("pp", width=78, minwidth=66, stretch=False, anchor="center")
        self.maps_tree.column("first", width=96, minwidth=86, stretch=False, anchor="center")
        self.maps_tree.column("last", width=112, minwidth=100, stretch=False, anchor="center")
        self.maps_tree.grid(row=0, column=0, sticky="nsew")
        maps_scroll = ttk.Scrollbar(card, orient="vertical", command=self.maps_tree.yview)
        maps_scroll.grid(row=0, column=1, sticky="ns")
        maps_hscroll = ttk.Scrollbar(card, orient="horizontal", command=self.maps_tree.xview)
        maps_hscroll.grid(row=1, column=0, sticky="ew")
        _attach_autohide_scrollbar(self.maps_tree, maps_scroll, "vertical")
        _attach_autohide_scrollbar(
            self.maps_tree, maps_hscroll, "horizontal"
        )
        self.maps_tree.tag_configure("odd", background=ROW_ODD)
        self.maps_tree.tag_configure("highlighted", background=ROW_TODAY)
        self.maps_tree.bind("<Double-1>", self._open_maps_tree_summary)


    def _build_summary_tab(self) -> None:
        stats = tk.Frame(self.tab_summary, bg=BG)
        stats.pack(fill="x", pady=(8, 0))

        self.stat_vars: Dict[str, tk.StringVar] = {}
        cards = (
            ("total", "Всего игр"),
            ("active_days", "Дней с игрой"),
            ("unique_maps", "Уникальных карт"),
            ("current_streak", "Серия сейчас"),
            ("best_streak", "Лучшая серия"),
            ("avg", "В среднем за день"),
        )
        for index, (key, caption) in enumerate(cards):
            card = tk.Frame(stats, bg=CARD, highlightbackground=BORDER, highlightthickness=1)
            card.grid(
                row=0, column=index, sticky="nsew",
                padx=(3, 3),
            )
            variable = tk.StringVar(value="—")
            self.stat_vars[key] = variable
            tk.Label(
                card, textvariable=variable, bg=CARD, fg=TEXT,
                font=("Segoe UI Semibold", 16), anchor="center",
            ).pack(fill="x", padx=13, pady=(9, 0))
            tk.Label(
                card, text=caption, bg=CARD, fg=MUTED,
                font=("Segoe UI", 8), anchor="center",
            ).pack(fill="x", padx=13, pady=(0, 9))
            stats.columnconfigure(index, weight=1, uniform="summary")

        profile_card = tk.Frame(
            self.tab_summary, bg=CARD, highlightbackground=BORDER,
            highlightthickness=1,
        )
        profile_card.pack(fill="x", pady=(8, 0), padx=3)
        self.profile_canvas = tk.Canvas(
            profile_card, bg=CARD, height=96, highlightthickness=0, bd=0,
        )
        self.profile_canvas.pack(fill="x")
        self.profile_canvas.bind(
            "<Configure>", self._on_profile_canvas_configure
        )
        self.profile_canvas.bind(
            "<Motion>", self._on_profile_motion, add="+"
        )
        self.profile_canvas.bind(
            "<Leave>", self._on_profile_leave, add="+"
        )
        self.profile_avatar = tk.Canvas(
            self.profile_canvas, width=80, height=80, bg=CARD,
            highlightthickness=1, highlightbackground=BORDER, bd=0,
        )
        self.profile_avatar_photo = None
        self._draw_avatar_placeholder()
        self.profile_stats_var = tk.StringVar(
            value="Статистика Bancho ещё не загружена — нажми «Обновить»"
        )
        self.profile_updated_var = tk.StringVar(value="")
        self.profile_refresh_button = ttk.Button(
            self.profile_canvas, text="Обновить",
            command=self._request_online,
        )
        self._draw_profile_card()

        body = tk.Frame(self.tab_summary, bg=BG)
        body.pack(fill="both", expand=True, pady=(8, 0), padx=3)
        body.columnconfigure(0, weight=3)
        body.columnconfigure(1, weight=2)
        body.rowconfigure(0, weight=1)

        chart_card = tk.Frame(body, bg=CARD, highlightbackground=BORDER, highlightthickness=1)
        chart_card.grid(row=0, column=0, sticky="nsew", padx=(0, 5))
        chart_head = tk.Frame(chart_card, bg=CARD)
        chart_head.pack(fill="x", padx=14, pady=(10, 0))
        tk.Label(
            chart_head, text="Игр по месяцам", bg=CARD, fg=TEXT,
            font=("Segoe UI Semibold", 11),
        ).pack(side="left")
        legend = tk.Frame(chart_head, bg=CARD)
        legend.pack(side="right")
        self.month_legend_local = tk.Label(
            legend, text="■ scores.db", bg=CARD, fg=PINK,
            font=("Segoe UI", 8),
        )
        self.month_legend_local.pack(side="left")
        self.month_legend_official = tk.Label(
            legend, text="■ Bancho", bg=CARD, fg=BLUE,
            font=("Segoe UI", 8),
        )
        self.month_legend_official.pack(side="left", padx=(7, 0))
        tk.Label(
            legend, text="все месяцы · клик", bg=CARD, fg=MUTED,
            font=("Segoe UI", 8),
        ).pack(side="left", padx=(8, 0))
        self.chart = tk.Canvas(chart_card, bg=CARD, highlightthickness=0, height=180)
        self.chart.pack(fill="both", expand=True, padx=10, pady=(4, 0))
        self.chart_baseline = tk.Frame(chart_card, bg=GRID, height=1)
        self.chart_scroll = ttk.Scrollbar(
            chart_card, orient="horizontal", command=self.chart.xview
        )
        self.chart_scroll.pack(fill="x", padx=10, pady=(2, 6))
        self.chart.configure(
            xscrollcommand=self.chart_scroll.set,
            scrollregion=(0, 0, 0, 0),
        )
        self.chart.bind("<Configure>", self._on_chart_configure)
        self.chart.bind("<Button-1>", self._on_month_click)
        self.chart.bind("<Motion>", self._on_month_hover)
        self.chart.bind("<Leave>", lambda event: self.chart.delete("hover_tip"))
        self.chart.bind("<Shift-MouseWheel>", self._on_chart_wheel)
        self.chart.bind("<MouseWheel>", self._on_chart_wheel)

        top_card = tk.Frame(body, bg=CARD, highlightbackground=BORDER, highlightthickness=1)
        top_card.grid(row=0, column=1, sticky="nsew", padx=(5, 0))
        top_head = tk.Frame(top_card, bg=CARD)
        top_head.pack(fill="x", padx=14, pady=(10, 4))
        tk.Label(
            top_head, text="Топ карт за всё время", bg=CARD, fg=TEXT,
            font=("Segoe UI Semibold", 11), anchor="w",
        ).pack(side="left")
        self.top_source_var = tk.StringVar(value="")
        tk.Label(
            top_head, textvariable=self.top_source_var, bg=CARD, fg=MUTED,
            font=("Segoe UI", 8), anchor="e",
        ).pack(side="right")
        top_body = tk.Frame(top_card, bg=CARD)
        top_body.pack(fill="both", expand=True, padx=(8, 4), pady=(0, 8))
        self.top_tree = ttk.Treeview(
            top_body,
            columns=("num", "map", "plays"),
            show="headings",
            selectmode="none",
            height=10,
        )
        self.top_tree.heading("num", text="#")
        self.top_tree.heading("map", text="Карта")
        self.top_tree.heading("plays", text="Игр")
        self.top_tree.column("num", width=30, minwidth=26, stretch=False, anchor="center")
        self.top_tree.column("map", width=360, minwidth=180, stretch=True, anchor="w")
        self.top_tree.column("plays", width=55, minwidth=46, stretch=False, anchor="center")
        top_scroll = ttk.Scrollbar(
            top_body, orient="vertical", command=self.top_tree.yview
        )
        self.top_tree.configure(yscrollcommand=top_scroll.set)
        self.top_tree.pack(side="left", fill="both", expand=True)
        top_scroll.pack(side="right", fill="y")
        self.top_tree.bind("<Button-1>", self._on_top_map_click)
        self.top_tree.bind("<Motion>", self._on_top_map_motion)

    def _make_bg_arrow(self, parent) -> tk.Canvas:
        arrow = tk.Canvas(
            parent, width=36, height=36, bg=CARD, bd=0,
            highlightthickness=1, highlightbackground=PINK,
            cursor="fleur", takefocus=0,
        )
        arrow.create_line(
            18, 7, 18, 29, arrow="both", arrowshape=(6, 8, 4),
            fill=PINK, width=2,
        )
        arrow.create_line(
            7, 18, 29, 18, arrow="both", arrowshape=(6, 8, 4),
            fill=PINK, width=2,
        )
        return arrow

    def _editor_size(self) -> Tuple[int, int]:
        editor = getattr(self, "_bg_editor", None)
        if editor is None:
            return (0, 0)
        try:
            return (
                max(1, int(editor.winfo_width())),
                max(1, int(editor.winfo_height())),
            )
        except tk.TclError:
            return (0, 0)

    def _open_background_editor(self) -> None:
        if getattr(self, "_bg_editor", None) is not None:
            try:
                self._bg_editor.lift()
            except tk.TclError:
                pass
            return
        if not str(self.config.background_image or "").strip():
            messagebox.showinfo(
                "Фон",
                "Сначала выбери картинку фона в настройках.",
                parent=self.root,
            )
            return
        if str(self.config.background_mode or "cover").lower() != "cover":
            messagebox.showinfo(
                "Фон",
                "Позиция и масштаб настраиваются в режиме «Заполнить».",
                parent=self.root,
            )
            return
        if self._load_custom_background() is None:
            messagebox.showinfo(
                "Фон", "Не удалось открыть картинку фона.",
                parent=self.root,
            )
            return
        self._bg_editor_initial = (
            int(self.config.cover_pos_x),
            int(self.config.cover_pos_y),
            int(self.config.background_zoom or 100),
        )
        editor = tk.Frame(self.root, bg=BG)
        editor.place(x=0, y=0, relwidth=1, relheight=1)
        editor.lift()
        canvas = tk.Canvas(
            editor, bg=BG, highlightthickness=0, bd=0,
        )
        canvas.pack(fill="both", expand=True)
        canvas.bind(
            "<Configure>", lambda _event: self._schedule_bg_editor_draw()
        )
        canvas.bind("<MouseWheel>", self._bg_editor_wheel)
        arrow = self._make_bg_arrow(editor)
        arrow.bind("<ButtonPress-1>", self._bg_editor_press)
        arrow.bind("<B1-Motion>", self._bg_editor_drag)
        arrow.bind("<ButtonRelease-1>", self._bg_editor_drag)
        arrow.bind("<MouseWheel>", self._bg_editor_wheel)
        hint = tk.Label(
            editor, text="Тяни стрелку · колесо — масштаб",
            bg=CARD, fg=TEXT, font=("Segoe UI", 9),
            padx=10, pady=5,
            highlightthickness=1, highlightbackground=BORDER,
        )
        hint.place(x=18, y=16, anchor="nw")
        save_btn = tk.Button(
            editor, text="Сохранить", command=self._bg_editor_save,
            bg=PINK, fg=BUTTON_TEXT, activebackground="#ff7fb8",
            activeforeground=BUTTON_TEXT, bd=0, highlightthickness=0,
            relief="flat", cursor="hand2",
            font=("Segoe UI Semibold", 9), padx=16, pady=7,
        )
        save_btn.place(relx=1.0, rely=1.0, anchor="se", x=-18, y=-18)
        editor.update_idletasks()
        save_w = max(96, int(save_btn.winfo_reqwidth()))
        reset_btn = tk.Button(
            editor, text="Сбросить", command=self._bg_editor_reset,
            bg=CARD, fg=TEXT, activebackground=BORDER,
            activeforeground=TEXT, bd=0, highlightthickness=1,
            highlightbackground=BORDER, relief="flat",
            cursor="hand2", font=("Segoe UI", 9),
            padx=14, pady=7,
        )
        reset_btn.place(
            relx=1.0, rely=1.0, anchor="se", x=-(18 + save_w + 8), y=-18
        )
        self._bg_editor = editor
        self._bg_editor_canvas = canvas
        self._bg_editor_arrow = arrow
        self._bg_editor_hint = hint
        self._bg_editor_buttons = (reset_btn, save_btn)
        self._bg_editor_draw_job = None
        self._bg_editor_escape_id = self.root.bind(
            "<Escape>", lambda _event: self._bg_editor_cancel(), add="+"
        )
        self._draw_bg_editor()
        editor.update_idletasks()
        self._place_bg_editor_arrow()
        for widget in (arrow, hint, reset_btn, save_btn):
            self._raise_bg_widget(widget)
        try:
            editor.focus_set()
        except tk.TclError:
            pass

    def _raise_bg_widget(self, widget) -> None:
        try:
            widget.tk.call("raise", widget._w)
        except tk.TclError:
            pass

    def _place_bg_editor_arrow(self) -> None:
        arrow = getattr(self, "_bg_editor_arrow", None)
        if arrow is None:
            return
        pos_x = max(3, min(97, int(self.config.cover_pos_x)))
        pos_y = max(3, min(97, int(self.config.cover_pos_y)))
        try:
            arrow.place(
                relx=pos_x / 100, rely=pos_y / 100,
                anchor="center", width=36, height=36,
            )
            self._raise_bg_widget(arrow)
        except tk.TclError:
            pass

    def _schedule_bg_editor_draw(self) -> None:
        if getattr(self, "_bg_editor", None) is None:
            return
        job = getattr(self, "_bg_editor_draw_job", None)
        if job is not None:
            try:
                self.root.after_cancel(job)
            except tk.TclError:
                pass
        self._bg_editor_draw_job = self.root.after(
            60, self._draw_bg_editor
        )

    def _draw_bg_editor(self) -> None:
        self._bg_editor_draw_job = None
        canvas = getattr(self, "_bg_editor_canvas", None)
        if canvas is None:
            return
        width, height = self._editor_size()
        if width <= 0 or height <= 0:
            return
        image = self._load_custom_background()
        if image is None:
            return
        try:
            from PIL import ImageTk
            frame = self._render_app_background(
                image, width, height, "cover"
            )
            photo = ImageTk.PhotoImage(frame)
            canvas.delete("all")
            canvas.create_image(0, 0, image=photo, anchor="nw")
            self._bg_editor_photo = photo
        except Exception:
            return
        self._place_bg_editor_arrow()

    def _bg_editor_press(self, event=None) -> None:
        arrow = getattr(self, "_bg_editor_arrow", None)
        if arrow is not None:
            self._raise_bg_widget(arrow)

    def _bg_editor_drag(self, event=None) -> None:
        if event is None or getattr(self, "_bg_editor", None) is None:
            return
        width, height = self._editor_size()
        if width <= 0 or height <= 0:
            return
        editor = self._bg_editor
        x = max(
            0, min(width, int(event.x_root - editor.winfo_rootx()))
        )
        y = max(
            0, min(height, int(event.y_root - editor.winfo_rooty()))
        )
        pos_x = max(0, min(100, round(x * 100 / width)))
        pos_y = max(0, min(100, round(y * 100 / height)))
        self.config.cover_pos_x = pos_x
        self.config.cover_pos_y = pos_y
        self.config.data["cover_pos_x"] = pos_x
        self.config.data["cover_pos_y"] = pos_y
        self._schedule_bg_editor_draw()

    def _bg_editor_wheel(self, event=None) -> str:
        if event is None or not event.delta:
            return "break"
        step = 5 if event.delta > 0 else -5
        try:
            current = int(self.config.background_zoom or 100)
        except (TypeError, ValueError):
            current = 100
        zoom = max(100, min(300, current + step))
        if zoom != current:
            self.config.background_zoom = zoom
            self.config.data["background_zoom"] = zoom
            self._schedule_bg_editor_draw()
        return "break"

    def _bg_editor_reset(self) -> None:
        self.config.cover_pos_x = 50
        self.config.cover_pos_y = 50
        self.config.background_zoom = 100
        self.config.data["cover_pos_x"] = 50
        self.config.data["cover_pos_y"] = 50
        self.config.data["background_zoom"] = 100
        self._schedule_bg_editor_draw()

    def _bg_editor_save(self) -> None:
        try:
            save_config(self.config_path, self.config)
        except OSError:
            pass
        self._close_bg_editor()
        self._app_bg_photo_key = None
        self._schedule_app_background()
        if getattr(self, "_settings_return_after_bg", False):
            self._settings_return_after_bg = False
            self.root.after(60, self._reopen_settings)

    def _bg_editor_cancel(self) -> None:
        initial = getattr(self, "_bg_editor_initial", None)
        if initial is not None:
            x, y, zoom = initial
            self.config.cover_pos_x = x
            self.config.cover_pos_y = y
            self.config.background_zoom = zoom
            self.config.data["cover_pos_x"] = x
            self.config.data["cover_pos_y"] = y
            self.config.data["background_zoom"] = zoom
        self._close_bg_editor()
        self._app_bg_photo_key = None
        self._schedule_app_background()
        if getattr(self, "_settings_return_after_bg", False):
            self._settings_return_after_bg = False
            self.root.after(60, self._reopen_settings)

    def _close_bg_editor(self) -> None:
        job = getattr(self, "_bg_editor_draw_job", None)
        if job is not None:
            try:
                self.root.after_cancel(job)
            except tk.TclError:
                pass
        self._bg_editor_draw_job = None
        escape_id = getattr(self, "_bg_editor_escape_id", None)
        if escape_id is not None:
            try:
                self.root.unbind("<Escape>", escape_id)
            except tk.TclError:
                pass
        self._bg_editor_escape_id = None
        editor = getattr(self, "_bg_editor", None)
        if editor is not None:
            try:
                editor.destroy()
            except tk.TclError:
                pass
        self._bg_editor = None
        self._bg_editor_canvas = None
        self._bg_editor_arrow = None
        self._bg_editor_hint = None
        self._bg_editor_buttons = None
        self._bg_editor_photo = None
        self._bg_editor_initial = None


    def _build_quality_tab(self) -> None:
        head_bg = BG
        top = tk.Frame(self.tab_quality, bg=head_bg)
        top.pack(fill="x", pady=(8, 0))

        tk.Label(
            top, text="Качество игры", bg=head_bg, fg=TEXT,
            font=("Segoe UI Semibold", 12),
        ).pack(side="left")
        tk.Label(
            top, text="Период:", bg=head_bg, fg=MUTED,
            font=("Segoe UI", 8),
        ).pack(side="left", padx=(10, 0))
        period_box = tk.Frame(top, bg=head_bg)
        period_box.pack(side="left", padx=(4, 0))
        self.quality_period_var = tk.StringVar(value=str(self.quality_days))
        self.quality_period_spin = ttk.Spinbox(
            period_box, from_=1, to=3650, width=5,
            textvariable=self.quality_period_var,
            command=self._apply_quality_period,
        )
        self.quality_period_spin.pack(side="left")
        self.quality_period_spin.bind("<Return>", self._apply_quality_period)
        self.quality_period_spin.bind("<FocusOut>", self._apply_quality_period)
        self.quality_period_value_label = tk.Label(
            period_box, text="", bg=head_bg, fg=TEXT,
            font=("Segoe UI", 9),
        )
        self.quality_period_caption_var = tk.StringVar(value="игровых дней")
        tk.Label(
            top, textvariable=self.quality_period_caption_var,
            bg=head_bg, fg=MUTED, font=("Segoe UI", 8),
        ).pack(side="left", padx=(4, 0))
        self.od8_var = tk.BooleanVar(value=True)
        self.quality_ranked_only_var = tk.BooleanVar(
            value=bool(self.config.quality_ranked_only)
        )
        self.quality_filters_button = ttk.Button(
            top, text=i18n.tr("Фильтры") + " ▾",
        )
        self.quality_filters_button.pack(side="left", padx=(8, 0))
        if not hasattr(self, "quality_completed_only_var"):
            self.quality_completed_only_var = tk.BooleanVar(value=False)
        if not hasattr(self, "quality_live_only_var"):
            self.quality_live_only_var = tk.BooleanVar(value=False)
        if not hasattr(self, "quality_mode_filter_var"):
            self.quality_mode_filter_var = tk.IntVar(value=-1)
        if not hasattr(self, "quality_mod_vars"):
            self.quality_mod_vars = {}
        for name in QUALITY_MOD_FILTERS:
            if name not in self.quality_mod_vars:
                self.quality_mod_vars[name] = tk.BooleanVar(value=False)
        if not hasattr(self, "quality_stars_var"):
            self.quality_stars_var = tk.StringVar(value="all")

        def quality_filter_items():
            return [
                (
                    "check",
                    i18n.tr(f"аккураси при OD {self.target_od:g} (≈)"),
                    self.od8_var,
                    self._load_quality,
                ),
                (
                    "check",
                    i18n.tr("только ранкнутые"),
                    self.quality_ranked_only_var,
                    self._load_quality,
                ),
                ("separator",),
                (
                    "check",
                    i18n.tr("только завершённые"),
                    self.quality_completed_only_var,
                    self._load_quality,
                ),
                (
                    "check",
                    i18n.tr("только live-попытки"),
                    self.quality_live_only_var,
                    self._load_quality,
                ),
                (
                    "cascade",
                    i18n.tr("Режим"),
                    lambda: [
                        (
                            "radio", i18n.tr(label),
                            self.quality_mode_filter_var, value,
                            self._load_quality,
                        )
                        for label, value in (
                            ("Все режимы", -1),
                            ("osu!", 0),
                            ("taiko", 1),
                            ("catch", 2),
                            ("mania", 3),
                        )
                    ],
                ),
                (
                    "cascade",
                    i18n.tr("Моды"),
                    lambda: [
                        (
                            "check", name,
                            self.quality_mod_vars[name],
                            lambda n=name: self._on_quality_mod_toggle(n),
                        )
                        for name in QUALITY_MOD_FILTERS
                    ],
                ),
                (
                    "cascade",
                    i18n.tr("Сложность"),
                    lambda: [
                        (
                            "radio", i18n.tr(label),
                            self.quality_stars_var, value,
                            self._load_quality,
                        )
                        for label, value in (
                            ("Все", "all"),
                            ("< 4★", "<4"),
                            ("4–5★", "4-5"),
                            ("5–6★", "5-6"),
                            ("6★+", "6+"),
                        )
                    ],
                ),
            ]

        def show_quality_filters() -> None:
            popup = getattr(self, "_quality_filters_popup", None)
            if popup is not None and popup.window is not None:
                popup.close()
                return
            popup = DarkPopup(
                self.root, anchor=self.quality_filters_button
            )
            self._quality_filters_popup = popup
            popup.show(quality_filter_items())

        self.quality_filters_button.configure(command=show_quality_filters)
        self.live_status_var = tk.StringVar(value="")
        tk.Label(
            top, textvariable=self.live_status_var, bg=head_bg, fg=MUTED,
            font=("Segoe UI", 8),
        ).pack(side="right")

        stats = tk.Frame(self.tab_quality, bg=BG)
        stats.pack(fill="x", pady=(8, 0))
        stats.columnconfigure(0, weight=1, uniform="quality")
        stats.columnconfigure(1, weight=1, uniform="quality")
        self.quality_vars: Dict[str, tk.StringVar] = {}
        self.quality_caption_vars: Dict[str, tk.StringVar] = {}
        quality_cards = (
            ("hit", "Попадания"),
            ("acc", f"Аккураси · ≈ OD {self.target_od:g}"),
            ("ur", "Средний UR"),
            ("pp", "Лучший PP за попытку"),
        )
        for group_index in range(2):
            group = tk.Frame(stats, bg=BG)
            group.grid(
                row=0, column=group_index, sticky="nsew",
                padx=(0 if group_index == 0 else 5, 0),
            )
            group.columnconfigure(0, weight=1, uniform=f"q{group_index}")
            group.columnconfigure(1, weight=1, uniform=f"q{group_index}")
            for card_index in range(2):
                key, caption = quality_cards[group_index * 2 + card_index]
                card = tk.Frame(
                    group, bg=CARD, highlightbackground=BORDER,
                    highlightthickness=1,
                )
                card.grid(
                    row=0, column=card_index, sticky="nsew",
                    padx=(0, 3) if card_index == 0 else (3, 0),
                )
                variable = tk.StringVar(value="—")
                caption_var = tk.StringVar(value=caption)
                self.quality_vars[key] = variable
                self.quality_caption_vars[key] = caption_var
                tk.Label(
                    card, textvariable=variable, bg=CARD, fg=TEXT,
                    font=("Segoe UI Semibold", 16), anchor="center",
                ).pack(fill="x", padx=13, pady=(8, 0))
                tk.Label(
                    card, textvariable=caption_var, bg=CARD, fg=MUTED,
                    font=("Segoe UI", 8), anchor="center",
                ).pack(fill="x", padx=13, pady=(0, 8))

        grid = tk.Frame(self.tab_quality, bg=BG)
        grid.pack(fill="both", expand=True, pady=(8, 0))
        grid.columnconfigure(0, weight=1, uniform="quality")
        grid.columnconfigure(1, weight=1, uniform="quality")
        grid.rowconfigure(0, weight=1)
        grid.rowconfigure(1, weight=1)

        self.quality_canvases: Dict[str, tk.Canvas] = {}
        self.quality_chart_subtitles: Dict[str, Optional[tk.Label]] = {}
        self.quality_chart_titles: Dict[str, tk.Label] = {}

        def chart_card(row: int, column: int, key: str, title: str, subtitle: str):
            card = tk.Frame(grid, bg=CARD, highlightbackground=BORDER, highlightthickness=1)
            card.grid(
                row=row, column=column, sticky="nsew",
                padx=(0 if column == 0 else 5, 0), pady=(0 if row == 0 else 5, 0),
            )
            head = tk.Frame(card, bg=CARD)
            head.pack(fill="x", padx=12, pady=(7, 0))
            title_label = tk.Label(
                head, text=title, bg=CARD, fg=TEXT,
                font=("Segoe UI Semibold", 10),
            )
            title_label.pack(side="left")
            self.quality_chart_titles[key] = title_label
            if key == "acc":
                od_box = tk.Frame(head, bg=CARD)
                od_box.pack(side="right")
                tk.Label(
                    od_box, text="OD", bg=CARD, fg=MUTED,
                    font=("Segoe UI", 8),
                ).pack(side="left", padx=(0, 4))
                self.quality_od_var = tk.StringVar(
                    value=f"{self.target_od:g}"
                )
                self.quality_od_spin = ttk.Spinbox(
                    od_box, from_=0, to=10, increment=0.1, width=4,
                    textvariable=self.quality_od_var,
                    command=self._apply_quality_od,
                )
                self.quality_od_spin.pack(side="left")
                self.quality_od_spin.bind(
                    "<Return>", self._apply_quality_od
                )
                self.quality_od_spin.bind(
                    "<FocusOut>", self._apply_quality_od
                )
                self.quality_chart_subtitles[key] = None
            else:
                subtitle_label = tk.Label(
                    head, text=subtitle, bg=CARD, fg=MUTED,
                    font=("Segoe UI", 8),
                )
                subtitle_label.pack(side="right")
                self.quality_chart_subtitles[key] = subtitle_label
            canvas = tk.Canvas(card, bg=CARD, highlightthickness=0, height=115)
            canvas.pack(fill="both", expand=True, padx=8, pady=(2, 4))
            canvas.bind(
                "<Configure>",
                lambda event, c=canvas: self._on_quality_canvas_configure(
                    c, event
                ),
            )
            canvas.bind(
                "<Motion>",
                lambda event, c=canvas: self._on_chart_hover(c, event),
            )
            canvas.bind(
                "<Leave>",
                lambda event, c=canvas: c.delete("hover_tip"),
            )
            self.quality_canvases[key] = canvas

        chart_card(0, 0, "hit", "Процент попаданий", "все ноты, кроме промахов")
        chart_card(0, 1, "acc", "Аккураси", "с весом 100 и 50")
        chart_card(1, 0, "ur", "Средний UR", "меньше — стабильнее · live")
        chart_card(1, 1, "reasons", "Причины промахов", "и потерь комбо · live")

        highlights = tk.Frame(
            self.tab_quality, bg=CARD, highlightbackground=BORDER, highlightthickness=1
        )
        highlights.pack(fill="x", pady=(8, 0))
        head = tk.Frame(highlights, bg=CARD)
        head.pack(fill="x", padx=13, pady=(7, 2))
        tk.Label(
            head, text="Краткая сводка за день", bg=CARD, fg=TEXT,
            font=("Segoe UI Semibold", 10),
        ).pack(side="left")
        tk.Label(
            head, text="UR и фейлы — только с live-трекером", bg=CARD, fg=MUTED,
            font=("Segoe UI", 8),
        ).pack(side="right")

        body = tk.Frame(highlights, bg=CARD)
        body.pack(fill="x", padx=13, pady=(0, 7))
        body.columnconfigure(0, weight=1)
        body.columnconfigure(1, weight=1)
        self.highlight_left = tk.StringVar(value="—")
        self.highlight_right = tk.StringVar(value="—")
        tk.Label(
            body, textvariable=self.highlight_left, bg=CARD, fg=TEXT,
            font=("Segoe UI", 8), anchor="w", justify="left",
            wraplength=560,
        ).grid(row=0, column=0, sticky="w")
        tk.Label(
            body, textvariable=self.highlight_right, bg=CARD, fg=TEXT,
            font=("Segoe UI", 8), anchor="w", justify="left",
            wraplength=560,
        ).grid(row=0, column=1, sticky="w")


    def _start_worker(self) -> None:
        self._stop_worker()
        if not self.osu_dir:
            return
        self.worker = SyncWorker(
            self.osu_dir, self.db_path, self.config.interval, self.out_queue
        )
        self.worker.start()

    def _stop_worker(self) -> None:
        if self.worker is not None:
            self.worker.stop_worker()
            self.worker = None


    def _cancel_live_retry(self) -> None:
        if self._live_retry_job is not None:
            try:
                self.root.after_cancel(self._live_retry_job)
            except tk.TclError:
                pass
            self._live_retry_job = None

    def _start_live(self) -> None:
        self._cancel_live_retry()
        self._live_retry_count = 0
        self._try_start_live()

    def _try_start_live(self) -> None:
        self._live_retry_job = None
        if self.session_monitor is not None and not self.session_monitor.is_alive():
            self.session_monitor = None
            self.live_started = False
        if self.live_started or self.session_monitor is not None:
            return
        if not self.osu_dir:
            if hasattr(self, "live_status_var"):
                self.live_status_var.set("live: папка osu! не выбрана")
            return
        tracker = SessionMonitor(
            self.db_path,
            osu_dir=self.osu_dir,
            on_event=lambda event: self.out_queue.put(("live", event)),
            log_path=LOG_PATH,
        )
        if tracker.start(log_failure=self._live_retry_count == 0):
            self.session_monitor = tracker
            self.live_started = True
            self._live_retry_count = 0
            self.live_status_var.set("live-трекер: работает")
            return
        self.session_monitor = None
        self.live_started = False
        self._live_retry_count += 1
        self.live_status_var.set("live-трекер: ждёт завершения фонового")
        try:
            self._live_retry_job = self.root.after(
                2000, self._try_start_live
            )
        except tk.TclError:
            self._live_retry_job = None

    def _stop_live(self) -> None:
        self._cancel_live_retry()
        self._live_retry_count = 0
        if self.session_monitor is not None:
            self.session_monitor.stop()
            self.session_monitor = None
            self.live_started = False


    def _start_online(self) -> None:
        self._stop_online()
        if str(self.config.custom_server_url or "").strip():
            profile_user = self.profile_user
            if profile_user:
                self._request_profile_for(profile_user)
            return
        if not self.osu_user:
            return
        self.online_worker = OnlineWorker(
            self.db_path,
            self.osu_user,
            client_id=self.config.osu_client_id,
            client_secret=self.config.osu_client_secret,
            sync_osutrack=bool(self.config.osutrack_enabled),
            on_event=lambda kind, payload: self.out_queue.put(
                (f"online_{kind}", payload)
            ),
            log_path=LOG_PATH,
        )
        self.online_worker.start()

    def _stop_online(self) -> None:
        if self.online_worker is not None:
            self.online_worker.stop_worker()
            self.online_worker = None

    @property
    def profile_user(self) -> str:
        custom_url = str(self.config.custom_server_url or "").strip()
        if custom_url:
            user = str(self.config.custom_server_user or "").strip()
            if user:
                return user
            match = re.search(r"/(?:u|users)/(\d+)", custom_url)
            if not match:
                match = re.search(r"[?&]id=(\d+)", custom_url)
            if match:
                return f"id:{match.group(1)}"
            return str(self.osu_user or "").strip() or custom_url
        return str(self.player_filter or self.osu_user or "").strip()

    def _request_online(self) -> None:
        if str(self.config.custom_server_url or "").strip():
            profile_user = self.profile_user
            if not profile_user:
                self._set_status(
                    "Укажи ник на приватном сервере", error=True
                )
                return
            self._request_profile_for(profile_user)
            return
        profile_user = self.profile_user
        if (
            profile_user
            and profile_user.casefold()
            != str(self.osu_user or "").strip().casefold()
        ):
            self._request_profile_for(profile_user)
            return
        if self.online_worker is None:
            self._start_online()
        if self.online_worker is not None:
            self._set_status("Обновляю статистику osu!…")
            self.online_worker.request_update()

    def _request_profile_for(self, user: str) -> None:
        user = str(user or "").strip()
        if (
            not user
            or self._profile_fetch_user.casefold() == user.casefold()
        ):
            return
        self._profile_fetch_user = user
        custom_url = str(self.config.custom_server_url or "").strip()
        if custom_url:
            self._set_status(f"Загружаю профиль с {custom_url}…")
        else:
            self._set_status(f"Загружаю профиль Bancho: {user}…")
        threading.Thread(
            target=self._fetch_profile_bg, args=(user,), daemon=True
        ).start()

    def _refresh_profile_target(self) -> None:
        user = self.profile_user
        if not user:
            return
        snapshot = self.db.latest_profile_snapshot(user)
        fetched = str((snapshot or {}).get("fetched_at") or "")[:10]
        if fetched == date.today().isoformat():
            return
        if user.casefold() == str(self.osu_user or "").strip().casefold():
            self._request_online()
        else:
            self._request_profile_for(user)

    def _fetch_profile_bg(self, user: str) -> None:
        db = None
        custom_url = str(self.config.custom_server_url or "").strip()
        try:
            if custom_url:
                snapshot = fetch_custom_profile(custom_url, user)
                snapshot["user_key"] = (
                    str(user or snapshot.get("username") or "").casefold()
                )
            else:
                snapshot = fetch_profile(
                    user,
                    self.config.osu_client_id,
                    self.config.osu_client_secret,
                )
            db = PlayDB(self.db_path)
            db.save_profile_snapshot(snapshot)
            self.out_queue.put(
                ("profile_snapshot", {"user": user, "snapshot": snapshot})
            )
            user_id = str(snapshot.get("user_id") or "")
            if user_id and not custom_url:
                try:
                    monthly = fetch_monthly_playcounts(user_id)
                    key = str(snapshot.get("user_key") or user)
                    db.save_monthly_playcounts(key.strip().casefold(), monthly)
                    self.out_queue.put(("profile_monthly", {"user": user}))
                except Exception as exc:
                    append_log(LOG_PATH, f"Профиль osu! (месяцы): {exc}")
            elif custom_url:
                try:
                    monthly = fetch_custom_monthly_playcounts(
                        custom_url, user
                    )
                    if monthly:
                        key = str(snapshot.get("user_key") or user)
                        db.save_monthly_playcounts(
                            key.strip().casefold(), monthly
                        )
                        self.out_queue.put(
                            ("profile_monthly", {"user": user})
                        )
                except Exception as exc:
                    append_log(
                        LOG_PATH,
                        f"Профиль приватного сервера (месяцы): {exc}",
                    )
        except Exception as exc:
            self.out_queue.put(
                ("profile_error", {"user": user, "error": str(exc)})
            )
        finally:
            if db is not None:
                db.close()

    def _load_custom_background(self):
        path = str(self.config.background_image or "").strip()
        if not path:
            self._custom_background_image = None
            self._custom_background_key = None
            return None
        try:
            stat = Path(path).stat()
            key = (path, stat.st_mtime_ns)
        except OSError:
            return None
        if self._custom_background_key == key:
            return self._custom_background_image
        try:
            from PIL import Image
            image = Image.open(path).convert("RGB")
            self._custom_background_image = image
            self._custom_background_key = key
            return image
        except Exception:
            self._custom_background_image = None
            self._custom_background_key = key
            return None

    def _app_background_is_dark(self) -> bool:
        return theme_is_dark(self.config.theme)

    def _app_background_key_color(self) -> str:
        return (
            APP_BG_DARK_KEY
            if self._app_background_is_dark()
            else APP_BG_LIGHT_KEY
        )

    def _apply_app_background_palette(self) -> None:
        theme_name = resolve_theme(self.config.theme)
        palette = THEMES.get(theme_name, LIGHT_PALETTE)
        self._app_bg_base_color = str(palette.get("BG") or BG)
        self._app_bg_active = self._load_custom_background() is not None
        if self._app_bg_active:
            globals()["BG"] = self._app_background_key_color()

    def _setup_app_background(self) -> None:
        self._destroy_app_background()
        if not getattr(self, "_app_bg_active", False):
            return
        bg_targets = {
            str(BG).lower(),
            str(self._app_bg_base_color).lower(),
        }
        tab_button_set = set(getattr(self, "tab_buttons", {}).values())
        containers: List[Tuple[tk.Widget, tk.Label]] = []
        text_labels: List[tk.Label] = []
        for widget in list(self._walk_widgets(self.root)):
            if widget is getattr(self, "_bg_editor", None):
                continue
            if widget in tab_button_set:
                continue
            cls = widget.winfo_class()
            try:
                bg = str(widget.cget("bg")).lower()
            except tk.TclError:
                bg = ""
            if bg not in bg_targets:
                continue
            if cls in ("Tk", "Frame", "Panedwindow"):
                try:
                    bg_label = tk.Label(
                        widget,
                        bg=self._app_bg_base_color,
                        bd=0,
                        highlightthickness=0,
                    )
                    bg_label.place(x=0, y=0, relwidth=1, relheight=1)
                    bg_label.lower()
                    bg_label._is_app_bg_fill = True
                    if widget is getattr(self, "days_paned", None):
                        bg_label.configure(cursor="sb_h_double_arrow")
                        bg_label.bind(
                            "<B1-Motion>",
                            lambda e: self.days_paned.sash_place(0, e.x, 0),
                        )
                        bg_label.bind(
                            "<ButtonRelease-1>",
                            self._save_days_sash,
                        )
                    containers.append((widget, bg_label))
                    widget.bind(
                        "<Configure>",
                        lambda event, w=widget: self._on_bg_container_event(
                            event, w
                        ),
                        add="+",
                    )
                    widget.bind(
                        "<Map>",
                        lambda event, w=widget: self._on_bg_container_event(
                            event, w
                        ),
                        add="+",
                    )
                except tk.TclError:
                    pass
            elif cls == "Label" and not getattr(
                widget, "_is_app_bg_fill", False
            ):
                try:
                    tk.Label.configure(
                        widget,
                        bg=self._app_bg_base_color,
                        bd=0,
                        highlightthickness=0,
                        padx=0,
                        pady=0,
                    )
                except tk.TclError:
                    continue
                self._hook_bg_text_label(widget)
                try:
                    widget.bind(
                        "<Map>",
                        lambda e, w=widget: self._on_bg_container_event(e, w),
                        add="+",
                    )
                except tk.TclError:
                    pass
                text_labels.append(widget)
        self._app_bg_containers = containers
        self._app_bg_text_labels = text_labels
        for var in (
            getattr(self, "maps_count_var", None),
            getattr(self, "quality_period_caption_var", None),
            getattr(self, "live_status_var", None),
        ):
            if var is not None:
                try:
                    var.trace_add(
                        "write",
                        lambda *_args: self._schedule_app_background(delay=10),
                    )
                except tk.TclError:
                    pass
        self._schedule_app_background(delay=10)

    def _hook_bg_text_label(self, label: tk.Label) -> None:
        if getattr(label, "_bg_hooked", False):
            return
        label._bg_hooked = True

        def wrapped_configure(cnf=None, **kwargs):
            merged = {}
            if isinstance(cnf, dict):
                merged.update(cnf)
            merged.update(kwargs)
            if any(
                key in merged
                for key in ("text", "wraplength", "font", "textvariable")
            ):
                label._bg_slice_key = None
                label._bg_slice_photo = None
                label._bg_text_state = None
                result = tk.Label.configure(label, merged)
                self._schedule_app_background(delay=1)
                return result
            if cnf is not None:
                return tk.Label.configure(label, cnf, **kwargs)
            return tk.Label.configure(label, **kwargs)

        label.configure = wrapped_configure
        label.config = wrapped_configure

    def _on_bg_container_event(self, event, widget) -> None:
        if event is not None and getattr(event, "widget", None) is not widget:
            return
        if self._app_bg_job is None:
            self._schedule_app_background(delay=5)

    def _destroy_app_background(self) -> None:
        job = getattr(self, "_app_bg_job", None)
        if job is not None:
            try:
                self.root.after_cancel(job)
            except tk.TclError:
                pass
            self._app_bg_job = None
        for _cont, bg_label in list(getattr(self, "_app_bg_containers", ())):
            try:
                bg_label.destroy()
            except tk.TclError:
                pass
        for label in list(getattr(self, "_app_bg_text_labels", ())):
            try:
                tk.Label.configure(label, image="")
                label._bg_slice_photo = None
                label._bg_slice_key = None
                label._bg_text_state = None
            except tk.TclError:
                pass
        self._app_bg_containers = []
        self._app_bg_text_labels = []
        self._app_bg_window = None
        self._app_bg_label = None
        self._app_bg_photo = None
        self._app_bg_photo_key = None
        self._app_bg_frame = None

    def _on_root_configure(self, event=None) -> None:
        if event is not None and getattr(event, "widget", None) is not self.root:
            return
        self._sync_app_background()

    def _on_root_map(self, event=None) -> None:
        if event is not None and getattr(event, "widget", None) is not self.root:
            return
        try:
            self.root.after(20, self._sync_app_background)
        except tk.TclError:
            pass

    def _on_root_unmap(self, event=None) -> None:
        if event is not None and getattr(event, "widget", None) is not self.root:
            return
        self._hide_maps_mods_popup()

    def _on_root_destroy(self, event=None) -> None:
        if event is not None and getattr(event, "widget", None) is not self.root:
            return
        self._destroy_app_background()

    def _sync_app_background(self) -> None:
        if not getattr(self, "_app_bg_active", False):
            return
        self._schedule_app_background(delay=15)

    def _schedule_app_background(self, delay: int = 30) -> None:
        if not getattr(self, "_app_bg_active", False):
            return
        if self._app_bg_job is not None:
            try:
                self.root.after_cancel(self._app_bg_job)
            except tk.TclError:
                pass
        try:
            self._app_bg_job = self.root.after(
                max(5, int(delay)), self._draw_app_background
            )
        except tk.TclError:
            self._app_bg_job = None

    def _render_app_background(
        self, image, width: int, height: int, mode: str
    ):
        from PIL import Image
        image = image.convert("RGB")
        try:
            base_color = tuple(
                int(self._app_bg_base_color[index:index + 2], 16)
                for index in (1, 3, 5)
            )
        except (ValueError, IndexError):
            base_color = (10, 10, 16)
        if mode == "stretch":
            return image.resize((width, height), Image.LANCZOS)
        if mode == "contain":
            fitted = image.copy()
            fitted.thumbnail((width, height), Image.LANCZOS)
            base = Image.new("RGB", (width, height), base_color)
            base.paste(
                fitted,
                (
                    (width - fitted.width) // 2,
                    (height - fitted.height) // 2,
                ),
            )
            return base
        if mode == "center":
            base = Image.new("RGB", (width, height), base_color)
            base.paste(
                image,
                (
                    (width - image.width) // 2,
                    (height - image.height) // 2,
                ),
            )
            return base
        if mode == "tile":
            base = Image.new("RGB", (width, height), base_color)
            step_x = max(1, image.width)
            step_y = max(1, image.height)
            for y in range(0, height, step_y):
                for x in range(0, width, step_x):
                    base.paste(image, (x, y))
            return base
        try:
            zoom = max(
                100, min(300, int(self.config.background_zoom or 100))
            ) / 100.0
        except (TypeError, ValueError):
            zoom = 1.0
        scale = max(width / image.width, height / image.height) * zoom
        resized = image.resize(
            (
                max(1, int(image.width * scale)),
                max(1, int(image.height * scale)),
            ),
            Image.LANCZOS,
        )
        max_x = max(0, resized.width - width)
        max_y = max(0, resized.height - height)
        x = int(
            max_x * max(0, min(100, int(self.config.cover_pos_x))) / 100
        )
        y = int(
            max_y * max(0, min(100, int(self.config.cover_pos_y))) / 100
        )
        return resized.crop((x, y, x + width, y + height))

    def _crop_app_background(
        self, frame, x: int, y: int, width: int, height: int
    ):
        if (
            x >= 0
            and y >= 0
            and x + width <= frame.width
            and y + height <= frame.height
        ):
            return frame.crop((x, y, x + width, y + height))
        from PIL import Image
        base = Image.new("RGB", (width, height), self._app_bg_base_color)
        x0 = max(0, x)
        y0 = max(0, y)
        x1 = min(frame.width, x + width)
        y1 = min(frame.height, y + height)
        if x1 > x0 and y1 > y0:
            base.paste(frame.crop((x0, y0, x1, y1)), (x0 - x, y0 - y))
        return base

    def _draw_app_background(self) -> None:
        self._app_bg_job = None
        if not getattr(self, "_app_bg_active", False):
            return
        containers = getattr(self, "_app_bg_containers", None)
        text_labels = getattr(self, "_app_bg_text_labels", None)
        if not containers and not text_labels:
            return
        try:
            if (
                not self.root.winfo_ismapped()
                or self.root.state() in ("iconic", "withdrawn")
            ):
                return
            need_layout = False
            for label in text_labels or ():
                if not label.winfo_ismapped():
                    continue
                if getattr(label, "_bg_overlay_rgba", None) is not None:
                    continue
                text = str(tk.Label.cget(label, "text"))
                wrap = str(tk.Label.cget(label, "wraplength") or "")
                if (text, wrap) != getattr(label, "_bg_text_state", None):
                    tk.Label.configure(label, image="")
                    label._bg_text_state = (text, wrap)
                    label._bg_slice_key = None
                    label._bg_slice_photo = None
                    need_layout = True
            if need_layout:
                self.root.update_idletasks()
            width = int(self.root.winfo_width())
            height = int(self.root.winfo_height())
            if width < 20 or height < 20:
                return
            image = self._load_custom_background()
            if image is None:
                return
            mode = str(self.config.background_mode or "cover").lower()
            tint = bool(getattr(self.config, "background_tint", True))
            key = (
                self._custom_background_key,
                width,
                height,
                mode,
                int(self.config.cover_pos_x),
                int(self.config.cover_pos_y),
                int(getattr(self.config, "background_zoom", 100) or 100),
                self._app_bg_base_color,
                self._app_background_is_dark(),
                tint,
            )
            from PIL import Image, ImageTk
            frame = getattr(self, "_app_bg_frame", None)
            if key != self._app_bg_photo_key or frame is None:
                frame = self._render_app_background(
                    image, width, height, mode
                )
                if tint:
                    overlay = Image.new(
                        "RGB", (width, height), self._app_bg_base_color
                    )
                    ratio = 0.55 if self._app_background_is_dark() else 0.86
                    frame = Image.blend(frame, overlay, ratio)
                self._app_bg_frame = frame
                self._app_bg_photo_key = key
            root_x = int(self.root.winfo_rootx())
            root_y = int(self.root.winfo_rooty())
            for cont, bg_label in containers or ():
                if not cont.winfo_ismapped():
                    continue
                cw = int(cont.winfo_width())
                ch = int(cont.winfo_height())
                if cw <= 1 or ch <= 1:
                    continue
                cx = int(cont.winfo_rootx()) - root_x
                cy = int(cont.winfo_rooty()) - root_y
                slice_key = (key, cx, cy, cw, ch)
                if getattr(bg_label, "_bg_slice_key", None) != slice_key:
                    cache = getattr(bg_label, "_bg_slice_cache", None)
                    if cache is None:
                        cache = {}
                        bg_label._bg_slice_cache = cache
                    photo = cache.get(slice_key)
                    if photo is None:
                        crop = self._crop_app_background(frame, cx, cy, cw, ch)
                        photo = ImageTk.PhotoImage(crop)
                        if len(cache) >= 4:
                            cache.clear()
                        cache[slice_key] = photo
                    bg_label.configure(image=photo)
                    bg_label._bg_slice_photo = photo
                    bg_label._bg_slice_key = slice_key
                bg_label.lower()
            for label in text_labels or ():
                if not label.winfo_ismapped():
                    continue
                text = str(tk.Label.cget(label, "text"))
                lw = int(label.winfo_width())
                lh = int(label.winfo_height())
                if lw < 1 or lh < 1:
                    continue
                lx = int(label.winfo_rootx()) - root_x
                ly = int(label.winfo_rooty()) - root_y
                overlay_rgba = getattr(label, "_bg_overlay_rgba", None)
                wrap = str(tk.Label.cget(label, "wraplength") or "")
                slice_key = (
                    key, lx, ly, lw, lh, text, wrap,
                    id(overlay_rgba) if overlay_rgba is not None else 0,
                )
                if getattr(label, "_bg_slice_key", None) != slice_key:
                    cache = getattr(label, "_bg_slice_cache", None)
                    if cache is None:
                        cache = {}
                        label._bg_slice_cache = cache
                    photo = cache.get(slice_key)
                    if photo is None:
                        crop = self._crop_app_background(frame, lx, ly, lw, lh)
                        if overlay_rgba is not None:
                            base = crop.convert("RGBA")
                            ox = max(0, (lw - overlay_rgba.width) // 2)
                            oy = max(0, (lh - overlay_rgba.height) // 2)
                            base.alpha_composite(overlay_rgba, (ox, oy))
                            crop = base.convert("RGB")
                        photo = ImageTk.PhotoImage(crop)
                        if len(cache) >= 4:
                            cache.clear()
                        cache[slice_key] = photo
                    tk.Label.configure(
                        label,
                        image=photo,
                        compound="none" if overlay_rgba is not None else "center",
                    )
                    label._bg_slice_photo = photo
                    label._bg_slice_key = slice_key
        except Exception:
            pass

    def _refresh_app_background(self) -> None:
        active = self._load_custom_background() is not None
        if active != bool(getattr(self, "_app_bg_active", False)):
            self._rebuild_ui()
            return
        if active and not getattr(self, "_app_bg_containers", None):
            self._setup_app_background()
            return
        self._app_bg_photo_key = None
        self._app_bg_frame = None
        self._sync_app_background()

    def _on_profile_canvas_configure(self, event=None) -> None:
        width = int(getattr(event, "width", 0) or 0)
        height = int(getattr(event, "height", 0) or 0)
        if (width, height) == self._profile_canvas_size:
            return
        self._profile_canvas_size = (width, height)
        self._draw_profile_card()

    def _open_profile_page(self) -> None:
        user_id = str(getattr(self, "profile_user_id", "") or "").strip()
        username = clean_text(
            getattr(self, "profile_username", "") or getattr(self, "profile_user", "")
        )
        if not user_id and (not username or username == "osu!"):
            return
        base = str(getattr(self.config, "custom_server_url", "") or "").strip().rstrip("/")
        if not base:
            base = "https://osu.ppy.sh"
        elif not base.startswith(("http://", "https://")):
            base = f"https://{base}"
        if user_id:
            url = f"{base}/users/{user_id}"
        else:
            from urllib.parse import quote
            url = f"{base}/users/{quote(username)}"
        webbrowser.open(url)

    def _profile_tip_target(
        self, px: int, py: int
    ) -> Optional[Tuple[Tuple[int, int, int, int], str]]:
        team_box = getattr(self, "_team_hitbox", None)
        team_text = str(getattr(self, "_team_tip_text", "") or "").strip()
        if (
            team_box
            and team_text
            and team_box[0] <= px <= team_box[2]
            and team_box[1] <= py <= team_box[3]
        ):
            short = str(getattr(self, "profile_team_short_name", "") or "").strip()
            if short and short.casefold() != team_text.casefold():
                return team_box, f"[{short}] {team_text}"
            return team_box, team_text
        country_box = getattr(self, "_country_hitbox", None)
        code = str(getattr(self, "profile_country_code", "") or "").strip().upper()
        if (
            country_box
            and code
            and country_box[0] <= px <= country_box[2]
            and country_box[1] <= py <= country_box[3]
        ):
            return country_box, code
        return None

    def _on_profile_motion(self, event=None) -> None:
        if event is None:
            return
        name_box = getattr(self, "_name_hitbox", None)
        on_name = bool(
            name_box
            and name_box[0] <= event.x <= name_box[2]
            and name_box[1] <= event.y <= name_box[3]
        )
        canvas = getattr(self, "profile_canvas", None)
        if canvas is not None:
            desired = "hand2" if on_name else ""
            try:
                if canvas.cget("cursor") != desired:
                    canvas.configure(cursor=desired)
            except tk.TclError:
                pass
        target = self._profile_tip_target(event.x, event.y)
        if target is not None:
            _box, tip_text = target
            if self._team_tip_visible:
                if getattr(self, "_active_tip_text", None) != tip_text:
                    self._show_team_tip()
                else:
                    self._position_team_tip(event.x_root, event.y_root)
            elif self._team_hover_job is None:
                self._team_hover_job = self.root.after(
                    180, self._show_team_tip
                )
        else:
            self._hide_team_tip()

    def _on_profile_leave(self, event=None) -> None:
        canvas = getattr(self, "profile_canvas", None)
        if canvas is not None:
            try:
                if canvas.cget("cursor") != "":
                    canvas.configure(cursor="")
            except tk.TclError:
                pass
        self._hide_team_tip()

    def _profile_cover_press(self, event=None) -> None:
        if event is None or self.profile_cover_image is None:
            return
        self._profile_cover_drag = (
            event.x,
            event.y,
            int(getattr(self.config, "profile_cover_pos_x", 50)),
            int(getattr(self.config, "profile_cover_pos_y", 50)),
        )

    def _profile_cover_drag_motion(self, event=None) -> None:
        state = getattr(self, "_profile_cover_drag", None)
        if event is None or state is None:
            return
        start_x, start_y, start_px, start_py = state
        canvas = self.profile_canvas
        width = max(1, int(canvas.winfo_width()))
        height = 96
        dx = (event.x - start_x) * 100 / width
        dy = (event.y - start_y) * 100 / height
        pos_x = max(0, min(100, round(start_px - dx)))
        pos_y = max(0, min(100, round(start_py - dy)))
        if (
            pos_x == int(getattr(self.config, "profile_cover_pos_x", 50))
            and pos_y == int(getattr(self.config, "profile_cover_pos_y", 50))
        ):
            return
        self.config.profile_cover_pos_x = pos_x
        self.config.profile_cover_pos_y = pos_y
        self.config.data["profile_cover_pos_x"] = pos_x
        self.config.data["profile_cover_pos_y"] = pos_y
        self._draw_profile_card()

    def _profile_cover_release(self, event=None) -> None:
        if getattr(self, "_profile_cover_drag", None) is None:
            return
        self._profile_cover_drag = None
        try:
            save_config(self.config_path, self.config)
        except OSError:
            pass

    def _position_team_tip(self, ptr_x: int, ptr_y: int) -> None:
        tip = getattr(self, "_team_tip_window", None)
        if tip is None:
            return
        try:
            tip.update_idletasks()
            tw = max(1, tip.winfo_reqwidth())
            th = max(1, tip.winfo_reqheight())
            sw = max(320, self.root.winfo_screenwidth())
            sh = max(240, self.root.winfo_screenheight())
            cx = ptr_x + 12
            cy = ptr_y + 16
            if cx + tw + 8 > sw:
                cx = ptr_x - tw - 12
            if cy + th + 8 > sh:
                cy = ptr_y - th - 10
            cx = max(8, cx)
            cy = max(8, cy)
            tip.geometry(f"+{cx}+{cy}")
        except tk.TclError:
            pass

    def _show_team_tip(self) -> None:
        self._team_hover_job = None
        canvas = getattr(self, "profile_canvas", None)
        if canvas is None:
            return
        ptr_x = canvas.winfo_pointerx()
        ptr_y = canvas.winfo_pointery()
        px = ptr_x - canvas.winfo_rootx()
        py = ptr_y - canvas.winfo_rooty()
        target = self._profile_tip_target(px, py)
        if target is None:
            return
        _box, tip_text = target
        old_win = getattr(self, "_team_tip_window", None)
        if old_win is not None:
            try:
                old_win.destroy()
            except tk.TclError:
                pass
            self._team_tip_window = None
        tip = tk.Toplevel(self.root)
        tip.withdraw()
        tip.overrideredirect(True)
        tip.configure(bg=TOOLTIP_BORDER)
        try:
            tip.attributes("-topmost", True)
        except tk.TclError:
            pass
        inner = tk.Frame(tip, bg=TOOLTIP_BG, padx=9, pady=4)
        inner.pack(padx=1, pady=1)
        tk.Label(
            inner, text=tip_text, bg=TOOLTIP_BG, fg=TEXT,
            font=("Segoe UI Semibold", 9),
        ).pack()
        self._team_tip_window = tip
        self._active_tip_text = tip_text
        self._position_team_tip(ptr_x, ptr_y)
        tip.deiconify()
        self._team_tip_visible = True

    def _hide_team_tip(self) -> None:
        if self._team_hover_job is not None:
            try:
                self.root.after_cancel(self._team_hover_job)
            except tk.TclError:
                pass
            self._team_hover_job = None
        tip = getattr(self, "_team_tip_window", None)
        if tip is not None:
            try:
                tip.destroy()
            except tk.TclError:
                pass
            self._team_tip_window = None
        canvas = getattr(self, "profile_canvas", None)
        if canvas is not None:
            try:
                canvas.delete("team_tip")
            except tk.TclError:
                pass
        self._team_tip_visible = False

    def _profile_badge_photo(
        self,
        key: str,
        text: str,
        top_rgb: Tuple[int, int, int],
        bottom_rgb: Tuple[int, int, int],
        glow_rgb: Tuple[int, int, int],
    ):
        cache = getattr(self, "_profile_badge_cache", None)
        if cache is None:
            cache = {}
            self._profile_badge_cache = cache
        if key in cache:
            return cache[key]
        try:
            from PIL import Image, ImageDraw, ImageFilter, ImageFont, ImageTk
            font = None
            for fname in ("segoeuib.ttf", "arialbd.ttf", "calibrib.ttf"):
                try:
                    font = ImageFont.truetype(fname, 15)
                    break
                except OSError:
                    pass
            if font is None:
                font = ImageFont.load_default()
            pad_x, pad_y = 8, 6
            tmp = Image.new("RGBA", (1, 1), (0, 0, 0, 0))
            tmp_draw = ImageDraw.Draw(tmp)
            bbox = tmp_draw.textbbox((0, 0), text, font=font)
            tw = max(1, bbox[2] - bbox[0])
            th = max(1, bbox[3] - bbox[1])
            w = tw + pad_x * 2
            h = th + pad_y * 2
            tx = pad_x - bbox[0]
            ty = pad_y - bbox[1]

            mask = Image.new("L", (w, h), 0)
            ImageDraw.Draw(mask).text((tx, ty), text, font=font, fill=255)

            glow = Image.new("RGBA", (w, h), (*glow_rgb, 0))
            glow_alpha = mask.point(lambda a: min(255, int(a * 0.9)))
            glow.putalpha(glow_alpha)
            glow = glow.filter(ImageFilter.GaussianBlur(radius=3.2))

            grad = Image.new("RGBA", (w, h), (0, 0, 0, 0))
            grad_px = grad.load()
            y_start = max(0, pad_y)
            y_end = max(y_start + 1, pad_y + th)
            r0, g0, b0 = top_rgb
            r1, g1, b1 = bottom_rgb
            for y in range(h):
                t = max(0.0, min(1.0, (y - y_start) / (y_end - y_start)))
                r = int(r0 + t * (r1 - r0))
                g = int(g0 + t * (g1 - g0))
                b = int(b0 + t * (b1 - b0))
                for x in range(w):
                    grad_px[x, y] = (r, g, b, 255)
            grad.putalpha(mask)

            badge = Image.alpha_composite(glow, grad)
            photo = ImageTk.PhotoImage(badge)
            cache[key] = photo
            return photo
        except Exception:
            return None

    def _draw_profile_card(self) -> None:
        canvas = getattr(self, "profile_canvas", None)
        if canvas is None:
            return
        width = canvas.winfo_width()
        if width < 80:
            return
        height = 96
        self._hide_team_tip()
        self._team_hitbox = None
        self._country_hitbox = None
        self._team_tip_text = ""
        canvas.delete("profile")
        cover = self.profile_cover_image
        try:
            canvas.configure(cursor="")
        except tk.TclError:
            pass
        cover_key = (
            (
                id(cover), width, height,
                int(getattr(self.config, "profile_cover_pos_x", 50)),
                int(getattr(self.config, "profile_cover_pos_y", 50)),
            )
            if cover is not None else None
        )
        if (
            cover is not None
            and self.profile_cover_photo is not None
            and self._cover_photo_key == cover_key
        ):
            canvas.create_image(
                0, 0, image=self.profile_cover_photo,
                anchor="nw", tags="profile",
            )
            text_fill = "#f0f0f7"
            muted_fill = "#d2d2df"
        elif cover is not None:
            try:
                from PIL import Image, ImageTk
                image = cover.convert("RGB")
                mode = "cover"
                try:
                    base_color = tuple(
                        int(BG[index:index + 2], 16)
                        for index in (1, 3, 5)
                    )
                except (ValueError, IndexError):
                    base_color = (10, 10, 16)
                if mode == "stretch":
                    image = image.resize((width, height), Image.LANCZOS)
                elif mode == "contain":
                    fitted = image.copy()
                    fitted.thumbnail((width, height), Image.LANCZOS)
                    base = Image.new("RGB", (width, height), base_color)
                    base.paste(
                        fitted,
                        ((width - fitted.width) // 2,
                         (height - fitted.height) // 2),
                    )
                    image = base
                elif mode == "center":
                    base = Image.new("RGB", (width, height), base_color)
                    base.paste(
                        image,
                        ((width - image.width) // 2,
                         (height - image.height) // 2),
                    )
                    image = base
                elif mode == "tile":
                    base = Image.new("RGB", (width, height), base_color)
                    step_x = max(1, image.width)
                    step_y = max(1, image.height)
                    for y in range(0, height, step_y):
                        for x in range(0, width, step_x):
                            base.paste(image, (x, y))
                    image = base
                else:
                    scale = max(width / image.width, height / image.height)
                    resized = image.resize(
                        (max(1, int(image.width * scale)),
                         max(1, int(image.height * scale))),
                        Image.LANCZOS,
                    )
                    max_x = max(0, resized.width - width)
                    max_y = max(0, resized.height - height)
                    x = int(
                        max_x
                        * max(
                            0,
                            min(
                                100,
                                int(getattr(
                                    self.config,
                                    "profile_cover_pos_x", 50,
                                )),
                            ),
                        )
                        / 100
                    )
                    y = int(
                        max_y
                        * max(
                            0,
                            min(
                                100,
                                int(getattr(
                                    self.config,
                                    "profile_cover_pos_y", 50,
                                )),
                            ),
                        )
                        / 100
                    )
                    image = resized.crop((x, y, x + width, y + height))
                overlay = Image.new("RGB", (width, height), (10, 10, 16))
                blended = Image.blend(image, overlay, 0.55)
                photo = ImageTk.PhotoImage(blended)
                self.profile_cover_photo = photo
                self._cover_photo_key = cover_key
                canvas.create_image(
                    0, 0, image=photo, anchor="nw", tags="profile"
                )
                text_fill = "#f0f0f7"
                muted_fill = "#d2d2df"
            except Exception:
                cover = None
        if cover is None:
            canvas.create_rectangle(
                0, 0, width, height, fill=CARD, outline="", tags="profile"
            )
            text_fill = TEXT
            muted_fill = MUTED

        canvas.create_window(
            7, 7, window=self.profile_avatar, anchor="nw", tags="profile"
        )
        name_fill = "#ffffff" if cover is not None else TEXT
        name = display_player_name(self.profile_username) or "osu!"
        name_id = canvas.create_text(
            99, 18, text=name, anchor="w", fill=name_fill,
            font=("Comfortaa SemiBold", 20), tags="profile",
        )
        bbox = canvas.bbox(name_id)
        if bbox:
            name_width = bbox[2] - bbox[0]
            self._name_hitbox = bbox if (self.profile_user_id or self.profile_username) else None
        else:
            name_width = 60
            self._name_hitbox = None
        if self._name_hitbox is not None:
            canvas.tag_bind(
                name_id, "<Button-1>", lambda _e: self._open_profile_page()
            )

        flag_x = 99 + name_width + 8
        flag_y = bbox[3] - 8 if bbox else 32
        flag_item_id = None
        if self.profile_flag_photo is not None:
            flag_item_id = canvas.create_image(
                flag_x, flag_y, image=self.profile_flag_photo,
                anchor="sw", tags="profile",
            )
        elif self.profile_country_code:
            flag_item_id = canvas.create_text(
                flag_x, flag_y, text=self.profile_country_code,
                anchor="sw", fill=muted_fill,
                font=("Segoe UI Semibold", 8), tags="profile",
            )

        if flag_item_id is not None and self.profile_country_code:
            self._country_hitbox = canvas.bbox(flag_item_id)

        country_visible = bool(
            self.profile_flag_photo is not None or self.profile_country_code
        )
        team_x = flag_x + (30 if country_visible else 0)
        full_team_name = (
            self.profile_team_name or self.profile_team_short_name
        ).strip()
        team_item_id = None
        if self.profile_team_photo is not None:
            team_item_id = canvas.create_image(
                team_x, flag_y, image=self.profile_team_photo,
                anchor="sw", tags="profile",
            )
            if full_team_name:
                self._team_hitbox = (
                    team_x, flag_y - 16, team_x + 32, flag_y
                )
                self._team_tip_anchor = (team_x + 38, flag_y)
                self._team_tip_text = full_team_name
                self._team_tip_fill = text_fill
        elif full_team_name:
            short_name = full_team_name
            if len(short_name) > 22:
                short_name = short_name[:21] + "…"
            team_text_id = canvas.create_text(
                team_x, flag_y, text=short_name,
                anchor="sw", fill=muted_fill,
                font=("Segoe UI Semibold", 8), tags="profile",
            )
            team_item_id = team_text_id
            team_bbox = canvas.bbox(team_text_id)
        else:
            team_bbox = None

        raw_user = clean_text(self.profile_username or self.profile_user)
        badge_specs = {
            "vonuchiogyrec": (
                "beta_tester",
                "Beta Tester",
                (255, 242, 248),
                (255, 88, 166),
                (255, 110, 178),
            ),
            "igroedik69": (
                "loh",
                "лох",
                (222, 172, 124),
                (126, 70, 28),
                (156, 92, 42),
            ),
        }
        spec = badge_specs.get(raw_user.casefold())
        if spec is not None:
            badge = self._profile_badge_photo(*spec)
            if badge is not None:
                if self.profile_team_photo is not None:
                    badge_x = team_x + 40
                elif team_bbox is not None:
                    badge_x = team_bbox[2] + 10
                else:
                    badge_x = team_x + 4
                ref_bbox = (
                    canvas.bbox(team_item_id) if team_item_id is not None
                    else (
                        canvas.bbox(flag_item_id) if flag_item_id is not None
                        else None
                    )
                )
                if ref_bbox:
                    badge_y = (ref_bbox[1] + ref_bbox[3]) // 2
                else:
                    badge_y = flag_y - 8
                canvas.create_image(
                    badge_x, badge_y, image=badge,
                    anchor="w", tags="profile",
                )

        stats_text = self.profile_stats_var.get()
        canvas.create_text(
            99, 47, text=stats_text, anchor="w", fill=text_fill,
            font=("Segoe UI", 11), tags="profile",
            width=max(120, width - 99 - 210),
        )
        canvas.create_text(
            width - 14, 78, text=self.profile_updated_var.get(),
            anchor="e", fill=muted_fill, font=("Segoe UI", 9),
            tags="profile",
        )
        canvas.create_window(
            width - 14, 6, window=self.profile_refresh_button,
            anchor="ne", tags="profile",
        )

    def _draw_avatar_placeholder(self) -> None:
        canvas = getattr(self, "profile_avatar", None)
        if canvas is None:
            return
        canvas.delete("all")
        canvas.create_rectangle(
            1, 1, 79, 79, fill=ROW_TODAY, outline=BORDER
        )
        canvas.create_text(
            40, 40, text="osu!", fill=PINK,
            font=("Segoe UI Semibold", 13),
        )
        self.profile_avatar_photo = None

    def _set_profile_avatar(self, data: bytes) -> None:
        canvas = getattr(self, "profile_avatar", None)
        if canvas is None or not data:
            return
        try:
            from PIL import Image, ImageOps, ImageTk
            image = Image.open(io.BytesIO(data)).convert("RGBA")
            image = ImageOps.fit(image, (80, 80), Image.LANCZOS)
            background = Image.new("RGBA", (80, 80), "#ffffff")
            background.alpha_composite(image)
            photo = ImageTk.PhotoImage(background.convert("RGB"))
        except Exception:
            try:
                photo = tk.PhotoImage(data=data)
            except Exception:
                return
        canvas.delete("all")
        canvas.create_image(40, 40, image=photo, anchor="center")
        self.profile_avatar_photo = photo

    def _ensure_avatar(self, snapshot: Dict[str, object]) -> None:
        url = str(snapshot.get("avatar_url") or "").strip()
        if not url:
            return
        if self.profile_avatar_photo is not None and self._avatar_url == url:
            return
        if self.db.get_meta("avatar_cache_url", "") == url and AVATAR_CACHE.is_file():
            try:
                self._set_profile_avatar(AVATAR_CACHE.read_bytes())
                self._avatar_url = url
                return
            except OSError:
                pass
        if self._avatar_pending == url:
            return
        if (
            self.profile_avatar_photo is not None
            and time.time() - self._avatar_last_attempt < 3600
        ):
            return
        self._avatar_pending = url
        self._avatar_target = url
        self._avatar_last_attempt = time.time()
        threading.Thread(
            target=self._download_avatar, args=(url,), daemon=True
        ).start()

    def _download_avatar(self, url: str) -> None:
        try:
            request = urllib.request.Request(
                url,
                headers={
                    "User-Agent": "osu-play-log/1.0",
                    "Accept": "image/*",
                },
            )
            with urllib.request.urlopen(request, timeout=20) as response:
                data = response.read(2_000_000)
            if data:
                AVATAR_CACHE.parent.mkdir(parents=True, exist_ok=True)
                AVATAR_CACHE.write_bytes(data)
                self.out_queue.put(("avatar", {"url": url, "data": data}))
            else:
                self.out_queue.put(("avatar_error", {"url": url}))
        except Exception as exc:
            self.out_queue.put(
                ("avatar_error", {"url": url, "error": str(exc)})
            )

    def _set_profile_flag(self, data: bytes, code: str) -> None:
        if not data:
            return
        try:
            from PIL import Image, ImageTk
            image = Image.open(io.BytesIO(data)).convert("RGBA")
            image = image.resize((24, 16), Image.LANCZOS)
            self.profile_flag_photo = ImageTk.PhotoImage(image)
            self._flag_code = code.upper()
            self._draw_profile_card()
        except Exception:
            pass

    def _ensure_flag(self, code: str) -> None:
        code = str(code or "").upper()
        if not code:
            if self._flag_code:
                self._flag_code = ""
                self.profile_flag_photo = None
                self._draw_profile_card()
            return
        if self._flag_code == code and self.profile_flag_photo is not None:
            return
        FLAG_DIR.mkdir(parents=True, exist_ok=True)
        cache = FLAG_DIR / f"{code}.png"
        if cache.is_file():
            try:
                self._set_profile_flag(cache.read_bytes(), code)
                return
            except OSError:
                pass
        if self._flag_pending == code:
            return
        if (
            self.profile_flag_photo is not None
            and time.time() - self._flag_last_attempt < 3600
        ):
            return
        self._flag_pending = code
        self._flag_target = code
        self._flag_last_attempt = time.time()
        threading.Thread(
            target=self._download_flag, args=(code,), daemon=True
        ).start()

    def _download_flag(self, code: str) -> None:
        url = f"https://osu.ppy.sh/images/flags/{code}.png"
        try:
            request = urllib.request.Request(
                url,
                headers={
                    "User-Agent": "osu-play-log/1.0",
                    "Accept": "image/*",
                },
            )
            with urllib.request.urlopen(request, timeout=20) as response:
                data = response.read(500_000)
            if data:
                FLAG_DIR.mkdir(parents=True, exist_ok=True)
                (FLAG_DIR / f"{code}.png").write_bytes(data)
                self.out_queue.put(
                    ("flag", {"code": code, "data": data})
                )
            else:
                self.out_queue.put(("flag_error", {"code": code}))
        except Exception as exc:
            self.out_queue.put(
                ("flag_error", {"code": code, "error": str(exc)})
            )

    def _set_profile_team(self, data: bytes, url: str) -> None:
        if not data:
            return
        try:
            from PIL import Image, ImageDraw, ImageOps, ImageTk
            image = Image.open(io.BytesIO(data)).convert("RGBA")
            image = ImageOps.fit(image, (32, 16), Image.LANCZOS)
            mask_big = Image.new("L", (128, 64), 0)
            ImageDraw.Draw(mask_big).rounded_rectangle(
                (0, 0, 127, 63), radius=16, fill=255
            )
            mask = mask_big.resize((32, 16), Image.LANCZOS)
            image.putalpha(mask)
            self.profile_team_photo = ImageTk.PhotoImage(image)
            self._team_url = url
            self._draw_profile_card()
        except Exception as exc:
            append_log(LOG_PATH, f"Флаг команды: {exc}")

    def _ensure_team(self, snapshot: Dict[str, object]) -> None:
        url = str(snapshot.get("team_flag_url") or "").strip()
        if not url:
            if self.profile_team_photo is not None or self._team_url:
                self._team_url = ""
                self.profile_team_photo = None
                self._draw_profile_card()
            return
        if self._team_url == url and self.profile_team_photo is not None:
            return
        TEAM_FLAG_DIR.mkdir(parents=True, exist_ok=True)
        cache = TEAM_FLAG_DIR / (
            hashlib.sha1(url.encode("utf-8")).hexdigest() + ".png"
        )
        if cache.is_file():
            try:
                self._set_profile_team(cache.read_bytes(), url)
                return
            except OSError:
                pass
        if self._team_pending == url:
            return
        if (
            self.profile_team_photo is not None
            and time.time() - self._team_last_attempt < 3600
        ):
            return
        self._team_pending = url
        self._team_target = url
        self._team_last_attempt = time.time()
        threading.Thread(
            target=self._download_team_flag, args=(url,), daemon=True
        ).start()

    def _download_team_flag(self, url: str) -> None:
        try:
            request = urllib.request.Request(
                url,
                headers={
                    "User-Agent": "osu-play-log/1.0",
                    "Accept": "image/*",
                },
            )
            with urllib.request.urlopen(request, timeout=20) as response:
                data = response.read(1_000_000)
            if data:
                TEAM_FLAG_DIR.mkdir(parents=True, exist_ok=True)
                cache = TEAM_FLAG_DIR / (
                    hashlib.sha1(url.encode("utf-8")).hexdigest() + ".png"
                )
                cache.write_bytes(data)
                self.out_queue.put(
                    ("team", {"url": url, "data": data})
                )
            else:
                self.out_queue.put(("team_error", {"url": url}))
        except Exception as exc:
            self.out_queue.put(
                ("team_error", {"url": url, "error": str(exc)})
            )

    def _set_profile_cover(self, data: bytes) -> None:
        if not data:
            return
        try:
            from PIL import Image
            self.profile_cover_image = Image.open(
                io.BytesIO(data)
            ).convert("RGB")
            self._draw_profile_card()
        except Exception:
            pass

    def _ensure_cover(self, snapshot: Dict[str, object]) -> None:
        url = str(snapshot.get("cover_url") or "").strip()
        if not url:
            return
        if self.profile_cover_image is not None and self._cover_url == url:
            return
        if self.db.get_meta("cover_cache_url", "") == url and COVER_CACHE.is_file():
            try:
                self._set_profile_cover(COVER_CACHE.read_bytes())
                self._cover_url = url
                return
            except OSError:
                pass
        if self._cover_pending == url:
            return
        if (
            self.profile_cover_image is not None
            and time.time() - self._cover_last_attempt < 3600
        ):
            return
        self._cover_pending = url
        self._cover_target = url
        self._cover_last_attempt = time.time()
        threading.Thread(
            target=self._download_cover, args=(url,), daemon=True
        ).start()

    def _download_cover(self, url: str) -> None:
        try:
            request = urllib.request.Request(
                url,
                headers={
                    "User-Agent": "osu-play-log/1.0",
                    "Accept": "image/*",
                },
            )
            with urllib.request.urlopen(request, timeout=20) as response:
                data = response.read(6_000_000)
            if data:
                COVER_CACHE.parent.mkdir(parents=True, exist_ok=True)
                COVER_CACHE.write_bytes(data)
                self.out_queue.put(("cover", {"url": url, "data": data}))
            else:
                self.out_queue.put(("cover_error", {"url": url}))
        except Exception as exc:
            self.out_queue.put(
                ("cover_error", {"url": url, "error": str(exc)})
            )

    def _reset_profile_visuals(self) -> None:
        self.profile_avatar_photo = None
        self.profile_cover_image = None
        self.profile_cover_photo = None
        self._cover_photo_key = None
        self.profile_flag_photo = None
        self.profile_team_photo = None
        self.profile_team_name = ""
        self.profile_team_short_name = ""
        self.profile_name_photo = None
        self._avatar_url = ""
        self._cover_url = ""
        self._flag_code = ""
        self._team_url = ""
        self._avatar_pending = ""
        self._cover_pending = ""
        self._flag_pending = ""
        self._team_pending = ""
        self._avatar_target = ""
        self._cover_target = ""
        self._flag_target = ""
        self._team_target = ""
        self._avatar_last_attempt = 0.0
        self._cover_last_attempt = 0.0
        self._flag_last_attempt = 0.0
        self._team_last_attempt = 0.0
        self._draw_avatar_placeholder()
        self._draw_profile_card()

    def _official_month_counts_for_user(self) -> Dict[str, int]:
        user = self.profile_user
        snapshot = self.db.latest_profile_snapshot(user)
        key = str((snapshot or {}).get("user_key") or user or "")
        return self.db.official_monthly_counts(key.strip().casefold())

    def _load_profile(self) -> None:
        if not hasattr(self, "profile_stats_var"):
            return
        user = self.profile_user
        snapshot = self.db.latest_profile_snapshot(user)
        if not snapshot:
            self.profile_stats_var.set(
                "Статистика Bancho ещё не загружена — нажми «Обновить»"
            )
            self.profile_updated_var.set("")
            self.profile_username = user or "osu!"
            self.profile_user_id = ""
            self.profile_country_code = ""
            self.profile_team_name = ""
            self.profile_team_short_name = ""
            self._reset_profile_visuals()
            return

        if (
            not str(snapshot.get("team_flag_url") or "").strip()
            and not str(self.config.custom_server_url or "").strip()
            and str(self.profile_user or "").strip()
            and self.db.get_meta("team_refresh_done", "") != "1"
        ):
            self.db.set_meta("team_refresh_done", "1")
            self.root.after(
                600,
                lambda user=self.profile_user: self._request_profile_for(user),
            )

        parts = []
        pp = snapshot.get("pp")
        if pp is not None:
            parts.append(f"{fmt_int(int(round(float(pp))))} pp")
        rank = snapshot.get("global_rank")
        if rank is not None:
            rank_text = f"#{fmt_int(int(rank))}"
            country = snapshot.get("country_rank")
            if country is not None:
                rank_text += f" (страна #{fmt_int(int(country))})"
            parts.append(rank_text)
        accuracy = snapshot.get("accuracy")
        if accuracy is not None:
            parts.append(f"акк. {float(accuracy):.2f}%")
        playcount = snapshot.get("playcount")
        if playcount is not None:
            parts.append(
                f"{fmt_int(int(playcount))} "
                f"{plural(int(playcount), 'игра', 'игры', 'игр')}"
            )
        level = snapshot.get("level")
        if level is not None:
            parts.append(f"ур. {float(level):.2f}")
        username = str(snapshot.get("username") or user or "")
        self.profile_username = username or "osu!"
        self.profile_user_id = str(snapshot.get("user_id") or "")
        self.profile_country_code = str(
            snapshot.get("country_code") or ""
        ).upper()
        self.profile_team_name = str(snapshot.get("team_name") or "")
        self.profile_team_short_name = str(
            snapshot.get("team_short_name") or ""
        )

        self.profile_stats_var.set(" · ".join(parts) if parts else "—")
        fetched = str(snapshot.get("fetched_at") or "")
        source = str(snapshot.get("source") or "")
        source_names = {
            "osu-api": "osu! API",
            "osu-profile": "osu.ppy.sh",
            "osutrack": "osu!track",
        }
        bits = []
        if fetched:
            bits.append(f"обновлено {fetched[:16]}")
        if source.startswith("custom:"):
            parts_src = source.split(":", 2)
            host = parts_src[1] if len(parts_src) > 1 else ""
            mode = parts_src[2] if len(parts_src) > 2 else ""
            label = i18n.tr("приватный сервер") + f": {host}"
            if mode:
                label += f" ({mode})"
            bits.append(label)
        elif source:
            bits.append(source_names.get(source, source))
        self.profile_updated_var.set(" · ".join(bits))
        self._ensure_flag(self.profile_country_code)
        self._ensure_team(snapshot)
        self._ensure_cover(snapshot)
        self._draw_profile_card()
        self._ensure_avatar(snapshot)
        if hasattr(self, "chart"):
            self.official_month_counts = self._official_month_counts_for_user()
            self._draw_chart()

    def _handle_live_event(self, event: Dict[str, object]) -> None:
        if event.get("type") != "attempt":
            return
        self.known_total = self.db.total_plays()
        self._refresh_all()
        title = str(event.get("title") or "")
        title = title[4:].strip() if title.lower().startswith("osu!") else title
        title = title.lstrip("- ").strip()
        if len(title) > 60:
            title = title[:59] + "…"
        if event.get("completed"):
            word = "завершённая"
        else:
            word = "незавершённая (фейл/выход)"
        ur = event.get("ur")
        ur_text = f" · UR {ur:.1f}" if isinstance(ur, (int, float)) else ""
        self._set_status(f"Live: {word} попытка · {title}{ur_text}")


    def _ensure_pp_worker(self) -> None:
        if not PP_AVAILABLE or not self.osu_dir:
            return
        if self.pp_worker is not None and self.pp_worker.is_alive():
            return
        try:
            pending = self.db.pending_pp(1)
        except sqlite3.Error:
            return
        if not pending:
            return
        songs = Path(self.osu_dir) / "Songs"
        if not songs.is_dir():
            return
        self.pp_worker = PPWorker(self.db_path, songs, self.out_queue)
        self.pp_worker.start()

    def _stop_pp_worker(self) -> None:
        if self.pp_worker is not None:
            self.pp_worker.stop_worker()
            self.pp_worker = None

    def _request_sync(self) -> None:
        if self.worker is None:
            if self.osu_dir:
                self._start_worker()
            else:
                self._choose_dir()
                return
        self._set_status("Обновляю…")
        if self.worker is not None:
            self.worker.request_sync()

    def _drain_queue(self) -> None:
        try:
            for _ in range(100):
                kind, payload = self.out_queue.get_nowait()
                if kind == "status":
                    self._set_status(str(payload))
                elif kind == "error":
                    self._handle_error(str(payload))
                elif kind == "result":
                    self._handle_result(payload)
                elif kind == "live":
                    self._handle_live_event(payload)
                elif kind == "online_status":
                    self._set_status(str(payload))
                elif kind == "online_snapshot":
                    self._load_profile()
                    self._load_top_maps(force=True)
                    pp = payload.get("pp") if isinstance(payload, dict) else None
                    if pp is not None:
                        self._set_status(
                            f"Статистика Bancho обновлена · {float(pp):.0f} PP"
                        )
                elif kind == "online_monthly":
                    self.official_month_counts = (
                        self._official_month_counts_for_user()
                    )
                    self._draw_chart()
                elif kind == "online_pp_official":
                    count = (
                        int(payload.get("count") or 0)
                        if isinstance(payload, dict) else 0
                    )
                    self._refresh_all()
                    self._set_status(
                        f"PP с osu!track: обновлено {fmt_int(count)}"
                    )
                elif kind == "profile_snapshot":
                    if isinstance(payload, dict):
                        user = str(payload.get("user") or "")
                        if user.casefold() == self._profile_fetch_user.casefold():
                            self._profile_fetch_user = ""
                        if user.casefold() == self.profile_user.casefold():
                            self._load_profile()
                            self._load_top_maps(force=True)
                            snapshot = payload.get("snapshot")
                            pp = (
                                snapshot.get("pp")
                                if isinstance(snapshot, dict) else None
                            )
                            if pp is not None:
                                self._set_status(
                                    f"Профиль {user} обновлён · "
                                    f"{float(pp):.0f} PP"
                                )
                elif kind == "profile_monthly":
                    if isinstance(payload, dict):
                        user = str(payload.get("user") or "")
                        if user.casefold() == self._profile_fetch_user.casefold():
                            self._profile_fetch_user = ""
                        if user.casefold() == self.profile_user.casefold():
                            self.official_month_counts = (
                                self._official_month_counts_for_user()
                            )
                            self._draw_chart()
                elif kind == "top_maps_online":
                    self._top_maps_loading = False
                    if isinstance(payload, dict):
                        user_id = str(payload.get("user_id") or "")
                        maps = payload.get("maps")
                        if (
                            isinstance(maps, list)
                            and user_id == self._current_osu_user_id()
                        ):
                            self._top_maps_cache = maps
                            self._top_maps_fetched_at = time.time()
                            self._render_top_maps_online(maps)
                elif kind == "top_maps_error":
                    self._top_maps_loading = False
                    if isinstance(payload, dict):
                        user_id = str(payload.get("user_id") or "")
                        self._top_maps_retry_at = time.time() + 300
                        append_log(
                            LOG_PATH,
                            f"Топ карт osu!: {payload.get('error')}",
                        )
                        if user_id == self._current_osu_user_id():
                            if self.top_tree.get_children():
                                self._set_top_source("локальная база")
                            else:
                                self._set_top_source(
                                    "не удалось загрузить с Bancho"
                                )
                elif kind == "profile_error":
                    if isinstance(payload, dict):
                        user = str(payload.get("user") or "")
                        if user.casefold() == self._profile_fetch_user.casefold():
                            self._profile_fetch_user = ""
                        if user.casefold() == self.profile_user.casefold():
                            error = str(
                                payload.get("error") or "не загрузился"
                            )
                            source_label = (
                                "приватного сервера"
                                if str(
                                    self.config.custom_server_url or ""
                                ).strip()
                                else "Bancho"
                            )
                            append_log(
                                LOG_PATH, f"Профиль {source_label}: {error}"
                            )
                            self._set_status(
                                self._short_profile_error(error),
                                error=True,
                            )
                            self._load_profile()
                elif kind == "avatar":
                    if isinstance(payload, dict):
                        url = str(payload.get("url") or "")
                        if url and url == self._avatar_pending:
                            self._avatar_pending = ""
                        if url and url == self._avatar_target:
                            self._avatar_url = url
                            self._set_profile_avatar(payload.get("data") or b"")
                            self.db.set_meta("avatar_cache_url", url)
                elif kind == "avatar_error":
                    if isinstance(payload, dict):
                        url = str(payload.get("url") or "")
                        if url and url == self._avatar_pending:
                            self._avatar_pending = ""
                            append_log(
                                LOG_PATH,
                                f"Аватар: {payload.get('error') or 'не загрузился'}",
                            )
                elif kind == "cover":
                    if isinstance(payload, dict):
                        url = str(payload.get("url") or "")
                        if url and url == self._cover_pending:
                            self._cover_pending = ""
                        if url and url == self._cover_target:
                            self._cover_url = url
                            self._set_profile_cover(payload.get("data") or b"")
                            self.db.set_meta("cover_cache_url", url)
                elif kind == "cover_error":
                    if isinstance(payload, dict):
                        url = str(payload.get("url") or "")
                        if url and url == self._cover_pending:
                            self._cover_pending = ""
                            append_log(
                                LOG_PATH,
                                f"Фон профиля: "
                                f"{payload.get('error') or 'не загрузился'}",
                            )
                elif kind == "flag":
                    if isinstance(payload, dict):
                        code = str(payload.get("code") or "").upper()
                        if code and code == self._flag_pending:
                            self._flag_pending = ""
                        if code and code == self._flag_target:
                            self._set_profile_flag(
                                payload.get("data") or b"", code
                            )
                elif kind == "flag_error":
                    if isinstance(payload, dict):
                        code = str(payload.get("code") or "").upper()
                        if code and code == self._flag_pending:
                            self._flag_pending = ""
                            append_log(
                                LOG_PATH,
                                f"Флаг: {payload.get('error') or 'не загрузился'}",
                            )
                elif kind == "team":
                    if isinstance(payload, dict):
                        url = str(payload.get("url") or "")
                        if url and url == self._team_pending:
                            self._team_pending = ""
                        if url and url == self._team_target:
                            self._set_profile_team(
                                payload.get("data") or b"", url
                            )
                elif kind == "team_error":
                    if isinstance(payload, dict):
                        url = str(payload.get("url") or "")
                        if url and url == self._team_pending:
                            self._team_pending = ""
                            append_log(
                                LOG_PATH,
                                f"Команда: "
                                f"{payload.get('error') or 'не загрузилась'}",
                            )
                elif kind == "tray_show":
                    self._show_from_tray()
                elif kind == "tray_quit":
                    self._quit_app()
                    return
                elif kind == "online_error":
                    append_log(LOG_PATH, f"Онлайн: {payload}")
                    short_error = self._short_profile_error(str(payload))
                    if hasattr(self, "profile_updated_var"):
                        self.profile_updated_var.set(
                            f"ошибка: {short_error}"
                        )
                    self._set_status(short_error, error=True)
                elif kind == "pp_progress":
                    self._set_status(f"Считаю PP… {fmt_int(int(payload))} игр")
                elif kind == "pp_map_done":
                    if isinstance(payload, dict):
                        md5 = str(payload.get("md5") or "")
                        count = int(payload.get("count") or 0)
                        self._pp_map_running.discard(md5)
                        self._set_status(
                            f"PP посчитан для карты ({fmt_int(count)})"
                        )
                        self._refresh_all()
                        summary_window = self._map_pp_windows.get(md5)
                        if summary_window is not None:
                            try:
                                summary_window.destroy()
                            except tk.TclError:
                                pass
                            self._show_map_summary(md5)
                elif kind == "pp_map_error":
                    if isinstance(payload, dict):
                        md5 = str(payload.get("md5") or "")
                        self._pp_map_running.discard(md5)
                        append_log(LOG_PATH, f"PP карты: {payload.get('error')}")
                        self._set_status(
                            f"PP карты: {payload.get('error')}",
                            error=True,
                        )
                elif kind == "pp_done":
                    self.pp_worker = None
                    if int(payload) > 0:
                        self._set_status(f"PP посчитан для {fmt_int(int(payload))} игр")
                        self._refresh_all()
                elif kind == "pp_error":
                    self.pp_worker = None
                    append_log(LOG_PATH, f"PP: {payload}")
                elif kind == "replay_status":
                    self._set_status(str(payload))
                elif kind == "replay_error":
                    messagebox.showerror(
                        "Реплей", str(payload), parent=self.root
                    )
                elif kind == "replay_missing":
                    messagebox.showinfo(
                        "Реплей",
                        "Локальный .osr не найден, а у этой попытки нет "
                        "ID на сайте osu!.\n\n"
                        "Искал в папке osu!\\Replays, а также в Downloads, "
                        "Desktop и Documents.",
                        parent=self.root,
                    )
                elif kind == "replays_imported":
                    self._replays_imported = True
                    count = (
                        int(payload.get("count") or 0)
                        if isinstance(payload, dict) else 0
                    )
                    if count:
                        self._refresh_all()
                        self._set_status(
                            f"Импортировано реплеев: {fmt_int(count)}"
                        )
                elif kind == "replays_import_error":
                    self._set_status(
                        f"Импорт реплеев: {payload}", error=True
                    )
        except queue.Empty:
            pass
        try:
            if self.root.winfo_exists():
                self.root.after(300, self._drain_queue)
        except tk.TclError:
            pass

    def _detect_player_after_import(self) -> bool:
        if not getattr(self, "_auto_player_pending", False):
            return False
        player = self.db.most_common_player()
        if not player:
            return False
        self._auto_player_pending = False
        if not str(self.player_filter or "").strip():
            self.player_filter = player
            self.config.player_filter = player
            self.db.set_player_filter(player)
        if not str(self.osu_user or "").strip():
            self.osu_user = player
            self.config.osu_user = player
        try:
            save_config(self.config_path, self.config)
        except OSError:
            pass
        return True

    def _handle_result(self, result: SyncResult) -> None:
        changed = (
            result.total_plays != self.known_total
            or result.meta_stamp != self.known_stamp
            or result.beatmaps_updated
            or result.new_plays > 0
            or result.updated_plays > 0
        )
        needs_refresh = changed or (self.first_result and not self.had_data_at_start)
        self.known_total = result.total_plays
        self.known_stamp = result.meta_stamp
        if needs_refresh:
            detected_player = self._detect_player_after_import()
            self._refresh_all()
            if detected_player:
                self._refresh_profile_target()
        if self.first_result or result.new_plays or result.updated_plays or result.beatmaps_updated:
            self._ensure_pp_worker()

        now_text = datetime.now().strftime("%H:%M:%S")
        if self.first_result:
            if result.total_plays:
                row = self.db.conn.execute(
                    "SELECT COUNT(DISTINCT day) FROM active_plays"
                ).fetchone()
                day_count = int(row[0] or 0) if row else 0
                prefix = "База готова" if self.had_data_at_start else "История импортирована"
                self._set_status(
                    f"{prefix}: {fmt_int(result.total_plays)} "
                    f"{plural(result.total_plays, 'игра', 'игры', 'игр')} за "
                    f"{fmt_int(day_count)} {plural(day_count, 'день', 'дня', 'дней')}"
                )
            else:
                self._set_status("Готово. В scores.db пока нет сохранённых результатов.")
            self.first_result = False
        elif result.new_plays > 0 or result.updated_plays > 0:
            parts = []
            if result.new_plays:
                parts.append(f"добавлено {result.new_plays}")
            if result.updated_plays:
                parts.append(f"дополнено {result.updated_plays}")
            self._set_status(f"{', '.join(parts)} · {now_text}")
        else:
            self._set_status(f"Наблюдаю · проверено в {now_text}")
        self.last_error_text = ""
        if not self._replays_imported:
            self._import_replays_async()

    def _short_profile_error(self, error: str) -> str:
        text = " ".join(str(error or "").split())
        low = text.casefold()
        if (
            "404" in low
            or "no such user" in low
            or "not found" in low
            or "не найден" in low
        ):
            return "Пользователь не найден"
        if (
            "401" in low
            or "403" in low
            or "unauthorized" in low
            or "forbidden" in low
        ):
            return "Нет доступа к профилю"
        if "429" in low or "too many" in low or "rate limit" in low:
            return "Слишком много запросов, попробуй позже"
        if (
            "timeout" in low
            or "timed out" in low
            or "сеть недоступна" in low
            or "network" in low
        ):
            return "Не удалось загрузить профиль: нет сети"
        if (
            "500" in low
            or "502" in low
            or "503" in low
            or "server error" in low
        ):
            return "Ошибка сервера, попробуй позже"
        if len(text) > 90:
            text = text[:89].rstrip() + "…"
        return text or "Не удалось загрузить профиль"

    def _handle_error(self, message: str) -> None:
        self._set_status(f"Ошибка: {message}", error=True)
        if message != self.last_error_text:
            self.last_error_text = message
            append_log(LOG_PATH, f"GUI: {message}")

    # -- данные ------------------------------------------------------------

    def _refresh_all(self) -> None:
        try:
            self._load_days()
            self._load_summary()
            self._reload_all_maps()
            self._load_quality()
            self._update_counts()
            self._load_profile()
        except sqlite3.Error as exc:
            self._set_status(f"Ошибка базы: {exc}", error=True)

    def _update_counts(self) -> None:
        row = self.db.conn.execute(
            "SELECT COUNT(*), COUNT(DISTINCT day), COUNT(DISTINCT md5) FROM active_plays"
        ).fetchone()
        total = int(row[0] or 0) if row else 0
        days = int(row[1] or 0) if row else 0
        maps = int(row[2] or 0) if row else 0
        suffix = ""
        if self.player_filter:
            suffix = f" · только {self.player_filter}"
        self.count_var.set(
            f"{fmt_int(total)} игр · {fmt_int(maps)} карт · "
            f"{fmt_int(days)} {plural(days, 'день', 'дня', 'дней')}{suffix}"
        )

    def _poll_sessions(self) -> None:
        current_md5 = ""
        try:
            session_state = self.db.session_stamp()
            plays_state = self.db.today_plays_stamp(date.today().isoformat())
            show_current = (
                session_state[2]
                and self.selected_day == date.today().isoformat()
                and hasattr(self, "notebook")
                and self.notebook.select() == str(self.tab_days)
            )
            if show_current:
                current = self._current_osu_map()
                if current is not None:
                    current_md5 = str(current.get("md5") or "")
            stamp = (session_state, plays_state)
        except sqlite3.Error:
            try:
                self.root.after(2500, self._poll_sessions)
            except tk.TclError:
                pass
            return
        if self._session_stamp is None:
            self._session_stamp = stamp
            self._current_map_md5 = current_md5
        elif stamp != self._session_stamp:
            self._session_stamp = stamp
            self._current_map_md5 = current_md5
            self._refresh_sessions_ui()
        elif current_md5 != self._current_map_md5:
            self._current_map_md5 = current_md5
            self._update_current_row()
        try:
            self.root.after(2500, self._poll_sessions)
        except tk.TclError:
            pass

    def _refresh_sessions_ui(self) -> None:
        if not hasattr(self, "days_tree"):
            return
        try:
            self._load_days()
        except (sqlite3.Error, tk.TclError):
            pass

    def _day_performance_elo(self, row: Dict[str, object]) -> Optional[float]:
        acc = row.get("completed_accuracy")
        if acc is None:
            acc = row.get("avg_accuracy")
        hit = row.get("completed_hit_rate")
        if hit is None:
            hit = row.get("avg_hit_rate")
        ur = row.get("completed_ur")
        if ur is None:
            ur = row.get("avg_ur")
        weighted_sum = 0.0
        weight_total = 0.0
        if acc is not None:
            weighted_sum += (500.0 + (float(acc) - 85.0) * 55.0) * 0.45
            weight_total += 0.45
        if hit is not None:
            weighted_sum += (500.0 + (float(hit) - 85.0) * 45.0) * 0.25
            weight_total += 0.25
        if ur is not None:
            ur_score = 1250.0 + (140.0 - min(280.0, float(ur))) * 4.5
            weighted_sum += ur_score * 0.30
            weight_total += 0.30
        if weight_total <= 0.0:
            return None
        perf = weighted_sum / weight_total
        best_pp = row.get("best_pp")
        if best_pp is not None and float(best_pp) > 0:
            perf += (float(best_pp) ** 0.5) * 26.0
        return max(100.0, min(3500.0, perf))

    def _compute_daily_elo_map(
        self, rows: List[Dict[str, object]]
    ) -> Dict[str, Tuple[Optional[int], Optional[int]]]:
        ordered = sorted(rows, key=lambda item: str(item.get("day") or ""))
        result: Dict[str, Tuple[Optional[int], Optional[int]]] = {}
        prev_elo: Optional[float] = None
        prev_int: Optional[int] = None
        for item in ordered:
            day = str(item.get("day") or "")
            perf = self._day_performance_elo(item)
            if perf is None:
                result[day] = (None, None)
                continue
            if prev_elo is None:
                cur_elo = perf
                cur_int = max(0, min(3500, int(round(cur_elo))))
                delta = None
            else:
                completed_plays = max(
                    0,
                    int(item.get("plays") or 0) - int(item.get("failed") or 0),
                )
                alpha = (
                    min(0.45, 0.14 + 0.04 * min(completed_plays, 8))
                    if completed_plays > 0
                    else 0.08
                )
                cur_elo = prev_elo + alpha * (perf - prev_elo)
                cur_int = max(0, min(3500, int(round(cur_elo))))
                delta = cur_int - (prev_int if prev_int is not None else cur_int)
            prev_elo = cur_elo
            prev_int = cur_int
            result[day] = (cur_int, delta)
        self._daily_elo_cache = result
        return result

    @staticmethod
    def _format_elo_cell(
        elo: Optional[int], delta: Optional[int] = None
    ) -> str:
        if elo is None:
            return "—"
        return str(elo)

    def _daily_elo(self, row: Dict[str, object]) -> Optional[int]:
        perf = self._day_performance_elo(row)
        if perf is None:
            return None
        return max(0, min(3500, int(round(perf))))

    def _load_days(self) -> None:
        rows = [dict(row) for row in self.db.days()]
        elo_map = self._compute_daily_elo_map(rows)
        for row in rows:
            elo_val, elo_delta = elo_map.get(str(row["day"]), (None, None))
            row["elo"] = elo_val
            row["elo_delta"] = elo_delta
        if self.day_sort_key == "date":
            rows.sort(key=lambda row: str(row["day"]), reverse=self.day_sort_desc)
        elif self.day_sort_key == "plays":
            rows.sort(key=lambda row: int(row["plays"]), reverse=self.day_sort_desc)
        elif self.day_sort_key == "sessions":
            rows.sort(key=lambda row: int(row.get("sessions") or 0), reverse=self.day_sort_desc)
        elif self.day_sort_key == "elo":
            rows.sort(
                key=lambda row: int(row.get("elo") or -1),
                reverse=self.day_sort_desc,
            )
        else:
            rows.sort(key=lambda row: int(row["maps"]), reverse=self.day_sort_desc)

        tree = self.days_tree
        tree.delete(*tree.get_children())
        self._update_day_headings()

        today_iso = date.today().isoformat()
        days_set = set()
        for index, row in enumerate(rows):
            day = row["day"]
            days_set.add(day)
            if day == today_iso:
                tags = ("today",)
            elif index % 2:
                tags = ("odd",)
            else:
                tags = ()
            failed = int(row["failed"] or 0)
            date_text = format_day_short(day, True)
            if failed:
                date_text += f"  ✕{failed}"
            tree.insert(
                "",
                "end",
                iid=day,
                values=(
                    date_text,
                    fmt_int(row["plays"]),
                    fmt_int(row["maps"]),
                    fmt_int(int(row.get("sessions") or 0)),
                    self._format_elo_cell(row.get("elo"), row.get("elo_delta")),
                ),
                tags=tags,
            )

        self.days_hint.config(
            text=f"{fmt_int(len(rows))} {plural(len(rows), 'день', 'дня', 'дней')}"
        )

        target = None
        if self.selected_day in days_set:
            target = self.selected_day
        elif today_iso in days_set:
            target = today_iso
        elif rows:
            target = rows[0]["day"]

        self.selected_day = target
        if target is not None:
            self._loading_days = True
            tree.selection_set(target)
            tree.see(target)
            self._loading_days = False
            if self._days_tab_active():
                self._load_day_details(target)
            else:
                self._day_details_dirty = True
        else:
            self._clear_day_details()

    def _sort_days(self, column: str) -> None:
        if self.day_sort_key == column:
            self.day_sort_desc = not self.day_sort_desc
        else:
            self.day_sort_key = column
            self.day_sort_desc = True
        self._load_days()

    def _update_day_headings(self) -> None:
        labels = {
            "date": "Дата", "plays": "Игр", "maps": "Карт",
            "sessions": "Сес.", "elo": "Эло",
        }
        display: Dict[str, str] = {}
        for column, text in labels.items():
            if column == self.day_sort_key:
                text += "  ▼ " if self.day_sort_desc else "  ▲ "
            display[column] = text
            self.days_tree.heading(
                column, text=text, command=lambda c=column: self._sort_days(c)
            )

    def _on_day_selected(self, event=None) -> None:
        selection = self.days_tree.selection()
        if not selection:
            return
        self.selected_day = selection[0]
        if self._loading_days:
            return
        if self._days_tab_active():
            if (
                self._day_details_dirty
                or self._detail_day_loaded != selection[0]
            ):
                self._load_day_details(selection[0])
        else:
            self._day_details_dirty = True

    def _sort_detail(self, column: str) -> None:
        if self.detail_sort_key == column:
            self.detail_sort_desc = not self.detail_sort_desc
        else:
            self.detail_sort_key = column
            self.detail_sort_desc = column in ("plays", "miss", "acc", "ur", "pp", "last")
        if self.selected_day:
            self._load_day_details(self.selected_day)

    def _update_detail_headings(self) -> None:
        labels = {
            "plays": "Игр",
            "miss": "Миссы",
            "map": "Карта",
            "diff": "Сложность",
            "mods": "Моды",
            "acc": "Акк.",
            "ur": "UR",
            "pp": "PP",
            "last": "Время",
        }
        display: Dict[str, str] = {}
        for column, text in labels.items():
            if column == self.detail_sort_key:
                text += "  ▼ " if self.detail_sort_desc else "  ▲ "
            display[column] = text
            self.detail_tree.heading(
                column, text=text, command=lambda c=column: self._sort_detail(c)
            )
        self._fit_heading_widths(self.detail_tree, display)

    def _mods_label(self, row: Dict[str, object]) -> str:
        raw = str(row.get("mods_list") or "")
        values = []
        for part in raw.split(","):
            part = part.strip()
            if not part:
                continue
            try:
                values.append(int(part))
            except ValueError:
                continue
        labels = []
        for value in sorted(
            set(values), key=lambda item: (-bin(item).count("1"), item)
        ):
            label = mods_to_str(value) or "NM"
            if label not in labels:
                labels.append(label)
        if labels:
            return " / ".join(labels)
        return mods_to_str(row.get("mods_one")) or "NM"

    def _detail_map_values(
        self, row: Dict[str, object]
    ) -> tuple:
        plays = int(row.get("plays") or 0)
        failed = int(row.get("failed") or 0)
        mods_label = self._mods_label(row)
        last_played = str(row.get("last_played") or "")
        last_time = last_played[11:16] if len(last_played) >= 16 else "—"
        plays_label = fmt_int(plays)
        if failed:
            plays_label += f" ({failed}✕)"
        accuracy = row.get("avg_accuracy")
        ur = row.get("avg_ur")
        pp = row.get("best_pp")
        return (
            plays_label,
            fmt_int(int(row.get("misses") or 0)),
            self._map_label(row.get("artist"), row.get("title"), row.get("md5")),
            self._diff_label(row.get("diff"), row.get("mode"), row.get("stars")),
            mods_label,
            f"{float(accuracy):.1f}%" if accuracy is not None else "—",
            f"{float(ur):.0f}" if ur is not None else "—",
            self._pp_label(pp, row.get("ranked_status")),
            last_time,
        )

    def _detail_sort_value(self, row: Dict[str, object]):
        key = self.detail_sort_key
        if key == "plays":
            return int(row["plays"])
        if key == "miss":
            return int(row.get("misses") or 0)
        if key == "map":
            return self._map_label(
                row.get("artist"), row.get("title"), row.get("md5")
            ).casefold()
        if key == "diff":
            stars = row.get("stars")
            try:
                star_value = float(stars) if stars is not None else -1.0
            except (TypeError, ValueError):
                star_value = -1.0
            return (
                star_value,
                self._diff_label(
                    row.get("diff"), row.get("mode"), row.get("stars")
                ).casefold(),
            )
        if key == "mods":
            return self._mods_label(row).casefold()
        if key == "acc":
            value = row.get("avg_accuracy")
            return float(value) if value is not None else -1.0
        if key == "ur":
            value = row.get("avg_ur")
            return float(value) if value is not None else -1.0
        if key == "pp":
            value = row.get("best_pp")
            return float(value) if value is not None else -1.0
        return str(row.get("last_played") or "")

    def _sorted_detail_rows(self, rows):
        return sorted(
            rows,
            key=self._detail_sort_value,
            reverse=self.detail_sort_desc,
        )

    def _load_day_details(self, day: str) -> None:
        rows = [dict(row) for row in self.db.day_maps(day)]
        metrics = self.db.day_metrics(day)
        tree = self.detail_tree
        tree.delete(*tree.get_children())
        self._day_details_dirty = False
        self._detail_day_loaded = day
        self._update_detail_headings()

        total_plays = 0
        failed_total = 0
        ranked_maps = 0
        unranked_maps = 0
        ranked_plays = 0
        unranked_plays = 0
        for row in rows:
            plays = int(row["plays"])
            failed = int(row["failed"] or 0)
            total_plays += plays
            failed_total += failed
            if int(row.get("ranked_status") or 0) in (4, 5):
                ranked_maps += 1
                ranked_plays += plays
            else:
                unranked_maps += 1
                unranked_plays += plays

        def insert_map_row(
            row: Dict[str, object], iid: str, index: int
        ) -> None:
            failed = int(row.get("failed") or 0)
            tags = ("failed",) if failed else (
                ("odd",) if index % 2 else ()
            )
            tree.insert(
                "",
                "end",
                iid=iid,
                values=self._detail_map_values(row),
                tags=tags,
            )

        sessions = [
            dict(session)
            for session in self.db.day_sessions(day)
            if not str(session.get("ended_at") or "")
            or int(session.get("plays") or 0) > 0
        ]
        session_rows_by_id = {}
        for session in sessions:
            session_id = int(session.get("id") or 0)
            session_rows_by_id[session_id] = self._sorted_detail_rows([
                dict(row) for row in self.db.session_maps(session_id)
            ])

        def session_metric(session: Dict[str, object]):
            session_id = int(session.get("id") or 0)
            maps = session_rows_by_id.get(session_id, [])
            key = self.detail_sort_key
            if key == "plays":
                return int(session.get("plays") or 0)
            if key == "miss":
                return sum(int(row.get("misses") or 0) for row in maps)
            if key == "map":
                labels = [
                    self._map_label(
                        row.get("artist"), row.get("title"), row.get("md5")
                    ).casefold()
                    for row in maps
                ]
                return min(labels) if labels else ""
            if key == "diff":
                stars = []
                for row in maps:
                    try:
                        stars.append(
                            float(row.get("stars"))
                            if row.get("stars") is not None else -1.0
                        )
                    except (TypeError, ValueError):
                        stars.append(-1.0)
                return max(stars) if stars else -1.0
            if key == "mods":
                values = [
                    self._mods_label(row).casefold() for row in maps
                ]
                return min(values) if values else ""
            if key in ("acc", "ur"):
                total = 0
                weighted = 0.0
                for row in maps:
                    plays = int(row.get("plays") or 0)
                    value = row.get(
                        "avg_accuracy" if key == "acc" else "avg_ur"
                    )
                    if value is None:
                        continue
                    total += plays
                    weighted += float(value) * plays
                return weighted / total if total else -1.0
            if key == "pp":
                values = [
                    float(row.get("best_pp"))
                    for row in maps
                    if row.get("best_pp") is not None
                ]
                return max(values) if values else -1.0
            return str(
                session.get("ended_at")
                or session.get("last_seen")
                or session.get("started_at")
                or ""
            )

        active_sessions = [
            session for session in sessions
            if not str(session.get("ended_at") or "")
        ]
        ended_sessions = [
            session for session in sessions
            if str(session.get("ended_at") or "")
        ]
        active_sessions.sort(
            key=lambda session: str(session.get("started_at") or "")
        )
        ended_sessions.sort(
            key=session_metric,
            reverse=self.detail_sort_desc,
        )

        for session in active_sessions + ended_sessions:
            started = str(session.get("started_at") or "")
            ended = str(session.get("ended_at") or "")
            start_time = started[11:16] if len(started) >= 16 else "—"
            end_time = ended[11:16] if len(ended) >= 16 else "—"
            if ended:
                label = i18n.tr("Сессия завершена")
                if ended[:10] != started[:10]:
                    end_date = f"{ended[8:10]}.{ended[5:7]}"
                    span = f"{start_time}–{end_time} ({end_date})"
                else:
                    span = f"{start_time}–{end_time}"
            else:
                label = "● " + i18n.tr("Сессия идёт")
                span = f"с {start_time}"

            session_id = int(session.get("id") or 0)
            header_iid = f"session:{session_id}"
            tree.insert(
                "",
                "end",
                iid=header_iid,
                values=(
                    fmt_int(int(session.get("plays") or 0)),
                    "",
                    label,
                    span,
                    "",
                    "",
                    "",
                    "",
                    end_time if ended else "—",
                ),
                tags=("session",) if ended else ("session_active",),
            )

            session_rows = session_rows_by_id.get(session_id, [])
            last_iid = header_iid
            for map_index, map_row in enumerate(session_rows):
                md5 = str(map_row.get("md5") or "")
                last_iid = f"sessionmap:{session_id}:{md5}"
                insert_map_row(map_row, last_iid, map_index)

            if (
                not ended
                and day == date.today().isoformat()
                and self._days_tab_active()
            ):
                current = self._current_osu_map()
                if current is not None:
                    after_iid = last_iid
                    if (
                        self.detail_sort_key == "last"
                        and self.detail_sort_desc
                    ):
                        after_iid = header_iid
                    self._insert_current_row(
                        tree, session_id, current, after=after_iid
                    )

        if sessions:
            outside_rows = self._sorted_detail_rows([
                dict(row)
                for row in self.db.day_maps_outside_sessions(day)
            ])
            if outside_rows:
                tree.insert(
                    "",
                    "end",
                    iid="group:otherplays",
                    values=(
                        "", "", "Вне сессий", "", "", "", "", "", "",
                    ),
                    tags=("group",),
                )
                for map_index, map_row in enumerate(outside_rows):
                    insert_map_row(
                        map_row,
                        str(map_row.get("md5") or ""),
                        map_index,
                    )
        else:
            for map_index, map_row in enumerate(
                self._sorted_detail_rows(rows)
            ):
                insert_map_row(
                    map_row,
                    str(map_row.get("md5") or ""),
                    map_index,
                )

        tree.yview_moveto(0)
        self.day_title.config(text=format_day_long(day))
        sub = (
            f"{fmt_int(total_plays)} {plural(total_plays, 'игра', 'игры', 'игр')} · "
            f"{fmt_int(len(rows))} {plural(len(rows), 'карта', 'карты', 'карт')}"
        )
        if sessions:
            sub += (
                f" · {fmt_int(len(sessions))} "
                f"{plural(len(sessions), 'сессия', 'сессии', 'сессий')}"
            )
        if rows:
            sub += (
                f" · ранкнутых {fmt_int(ranked_maps)} / "
                f"неранкнутых {fmt_int(unranked_maps)}"
            )
        if failed_total:
            sub += f" · {fmt_int(failed_total)} {plural(failed_total, 'фейл', 'фейла', 'фейлов')}"
        self.day_sub.config(text=sub)

        parts = []
        if metrics.get("hit_rate") is not None:
            parts.append(f"попаданий {float(metrics['hit_rate']):.1f}%")
        if metrics.get("accuracy") is not None:
            parts.append(f"аккураси {float(metrics['accuracy']):.1f}%")
        if metrics.get("ur") is not None:
            parts.append(f"UR {float(metrics['ur']):.0f}")
        if metrics.get("misses") is not None:
            parts.append(f"миссов {fmt_int(int(metrics['misses']))}")
        if rows:
            parts.append(
                f"игр: ранк. {fmt_int(ranked_plays)} / "
                f"неранк. {fmt_int(unranked_plays)}"
            )
        if metrics.get("best_pp") is not None:
            parts.append(f"лучший PP {float(metrics['best_pp']):.0f}")
        elo_cache = getattr(self, "_daily_elo_cache", {})
        if day in elo_cache:
            elo, elo_delta = elo_cache[day]
        else:
            elo = self._daily_elo({
                "completed_accuracy": metrics.get("completed_accuracy"),
                "completed_hit_rate": metrics.get("completed_hit_rate"),
                "completed_ur": metrics.get("completed_ur"),
                "best_pp": metrics.get("best_pp"),
                "plays": len(rows),
                "failed": metrics.get("failed"),
            })
            elo_delta = None
        if elo is not None:
            parts.append(
                f"{i18n.tr('Эло')} {self._format_elo_cell(elo, elo_delta)}"
            )
        self.day_metrics.config(text=" · ".join(parts))

        if rows:
            self.detail_empty.place_forget()
        else:
            self.detail_empty.config(text="За этот день записей нет")
            self.detail_empty.place(relx=0.5, rely=0.5, anchor="center")

    def _current_osu_map(self) -> Optional[Dict[str, object]]:
        if os.name != "nt":
            return None
        try:
            from diary_sync import TitleMatcher, find_osu_pid, osu_window_title
            pid = find_osu_pid()
            if not pid:
                return None
            title = osu_window_title(pid)
            if not title:
                return None
            matcher = getattr(self, "_title_matcher", None)
            if matcher is None:
                matcher = TitleMatcher(self.db)
                self._title_matcher = matcher
            matcher.refresh(max_age=120)
            md5 = matcher.match(title)
            if not md5:
                return None
            row = self.db.conn.execute(
                "SELECT md5, artist, title, diff, mode, stars "
                "FROM beatmaps WHERE md5=?",
                (md5,),
            ).fetchone()
            return dict(row) if row is not None else {"md5": md5}
        except Exception:  # noqa: BLE001
            return None

    def _insert_current_row(
        self,
        tree: ttk.Treeview,
        session_id: int,
        current: Dict[str, object],
        after: Optional[str] = None,
    ) -> None:
        index: object = "end"
        if after and tree.exists(after):
            index = tree.index(after) + 1
        tree.insert(
            "",
            index,
            iid=f"sessionnow:{session_id}:{current.get('md5') or ''}",
            values=(
                "—",
                "—",
                self._map_label(
                    current.get("artist"),
                    current.get("title"),
                    current.get("md5"),
                ),
                self._diff_label(
                    current.get("diff"),
                    current.get("mode"),
                    current.get("stars"),
                ),
                "—",
                "—",
                "—",
                "—",
                datetime.now().strftime("%H:%M"),
            ),
            tags=("session_now",),
        )

    def _update_current_row(self) -> None:
        if (
            not hasattr(self, "detail_tree")
            or not self._days_tab_active()
            or self.selected_day != date.today().isoformat()
            or self._day_details_dirty
        ):
            return
        tree = self.detail_tree
        try:
            for iid in tree.get_children():
                if str(iid).startswith("sessionnow:"):
                    tree.delete(iid)
            row = self.db.conn.execute(
                "SELECT id FROM sessions WHERE ended_at IS NULL AND day=? "
                "ORDER BY id DESC LIMIT 1",
                (self.selected_day,),
            ).fetchone()
            if row is None:
                return
            session_id = int(row[0])
            header = f"session:{session_id}"
            if not tree.exists(header):
                return
            current = self._current_osu_map()
            if current is None:
                return
            after = header
            if not (
                self.detail_sort_key == "last"
                and self.detail_sort_desc
            ):
                prefix = f"sessionmap:{session_id}:"
                for iid in tree.get_children():
                    if str(iid).startswith(prefix):
                        after = str(iid)
            self._insert_current_row(tree, session_id, current, after=after)
        except (sqlite3.Error, tk.TclError):
            pass

    def _clear_day_details(self) -> None:
        self.detail_tree.delete(*self.detail_tree.get_children())
        self._detail_day_loaded = ""
        self._day_details_dirty = True
        self.day_title.config(text="Пока нет данных")
        self.day_sub.config(text="Сыграй карту в osu! — история появится здесь автоматически")
        self.day_metrics.config(text="")
        self.detail_empty.config(text="Здесь появятся карты за выбранный день")
        self.detail_empty.place(relx=0.5, rely=0.5, anchor="center")

    def _map_label(self, artist, title, md5, beatmap_id=0) -> str:
        artist = clean_text(artist)
        title = clean_text(title)
        if artist and title:
            return f"{artist} — {title}"
        if title or artist:
            return title or artist
        try:
            map_id = int(beatmap_id or 0)
        except (TypeError, ValueError):
            map_id = 0
        if map_id > 0:
            return f"osu! #{map_id}"
        return f"MD5 {str(md5)[:10]}…"

    def _search_norm(self, text) -> str:
        return " ".join(
            unicodedata.normalize("NFKC", str(text or ""))
            .casefold()
            .replace("ё", "е")
            .split()
        )

    def _map_set_id(self, summary: Dict[str, object]) -> int:
        try:
            set_id = int(summary.get("set_id") or 0)
        except (TypeError, ValueError):
            set_id = 0
        if set_id > 0:
            return set_id
        folder = str(summary.get("folder") or "").strip()
        prefix = folder.split(" ", 1)[0]
        if prefix.isdigit():
            return int(prefix)
        try:
            return max(0, int(summary.get("beatmap_id") or 0))
        except (TypeError, ValueError):
            return 0

    def _diff_label(self, diff, mode, stars) -> str:
        diff = clean_text(diff) or "—"
        if mode not in (None, 0):
            diff = f"{MODE_NAMES.get(mode, '?')} · {diff}"
        if stars:
            try:
                diff += f"   ★{float(stars):.2f}"
            except (TypeError, ValueError):
                pass
        return diff

    def _pp_label(self, pp, ranked_status=None) -> str:
        if pp is None:
            return "—"
        try:
            value = float(pp)
        except (TypeError, ValueError):
            return "—"
        text = f"{value:.0f}"
        try:
            status = int(ranked_status or 0)
        except (TypeError, ValueError):
            status = 0
        # На неранкнутых картах PP расчётный.
        return text if status in (4, 5) else f"≈{text}"

    def _fit_heading_widths(self, tree: ttk.Treeview, labels: Dict[str, str]) -> None:
        """Не даёт шапкам и стрелкам сортировки обрезаться."""
        style = ttk.Style()
        font_name = style.lookup("Treeview.Heading", "font") or "TkHeadingFont"
        try:
            font = tkfont.Font(font=font_name)
        except tk.TclError:
            font = tkfont.nametofont("TkHeadingFont")
        for column, text in labels.items():
            try:
                measured = str(text)
                suffix = ""
                for arrow in ("  ▼ ", "  ▲ ", "  ▼", "  ▲"):
                    if measured.endswith(arrow):
                        suffix = arrow
                        measured = measured[:-len(arrow)]
                        break
                measured = i18n.tr(measured) + suffix
                required = font.measure(measured) + 36
                current = int(tree.column(column, "width"))
            except (tk.TclError, ValueError):
                continue
            if required > current:
                tree.column(column, width=required)

    def _load_summary(self) -> None:
        summary = self.db.summary()
        self.stat_vars["total"].set(fmt_int(summary["total"]))
        self.stat_vars["active_days"].set(fmt_int(summary["active_days"]))
        self.stat_vars["unique_maps"].set(fmt_int(summary["unique_maps"]))
        current = int(summary["current_streak"])
        best = int(summary["best_streak"])
        self.stat_vars["current_streak"].set(
            f"{current} {plural(current, 'день', 'дня', 'дней')}"
        )
        self.stat_vars["best_streak"].set(
            f"{best} {plural(best, 'день', 'дня', 'дней')}"
        )
        self.stat_vars["avg"].set(f"{float(summary['avg_per_day']):.1f}".replace(".", ","))
        self.month_counts = self.db.monthly_counts()
        self.official_month_counts = self._official_month_counts_for_user()
        self._update_month_legend()
        self._load_top_maps()
        self._draw_chart()

    def _current_osu_user_id(self) -> str:
        user = self.profile_user
        if user:
            try:
                snapshot = self.db.latest_profile_snapshot(user)
            except Exception:  # noqa: BLE001
                snapshot = None
            if snapshot and snapshot.get("user_id"):
                return str(snapshot["user_id"]).strip()
        user_id = self.db.get_meta("osu_user_id", "").strip()
        if not user_id:
            return ""
        stored_user = self.db.get_meta("osu_username", "").strip()
        if user and stored_user and stored_user.casefold() != user.casefold():
            return ""
        return user_id

    def _set_top_source(self, text: str) -> None:
        if self.top_source_var is not None:
            self.top_source_var.set(text)

    def _refresh_account_stats(self) -> None:
        """Сбрасывает топ карт и месяцы при смене аккаунта/сервера."""
        if hasattr(self, "top_tree"):
            self._load_top_maps(force=True)
        if hasattr(self, "chart"):
            self.month_counts = self.db.monthly_counts()
            self.official_month_counts = self._official_month_counts_for_user()
            self._update_month_legend()
            self._draw_chart()

    def _find_local_md5(
        self,
        beatmap_id: int = 0,
        set_id: int = 0,
        artist: str = "",
        title: str = "",
        diff: str = "",
    ) -> str:
        """Ищет md5 локальной карты по данным с сайта osu!."""
        try:
            if beatmap_id:
                row = self.db.conn.execute(
                    "SELECT md5 FROM beatmaps WHERE beatmap_id=? LIMIT 1",
                    (int(beatmap_id),),
                ).fetchone()
                if row and row[0]:
                    return str(row[0])
            if set_id and diff:
                row = self.db.conn.execute(
                    """SELECT md5 FROM beatmaps
                       WHERE set_id=? AND lower(diff)=lower(?) LIMIT 1""",
                    (int(set_id), diff),
                ).fetchone()
                if row and row[0]:
                    return str(row[0])
            if artist and title and diff:
                row = self.db.conn.execute(
                    """SELECT md5 FROM beatmaps
                       WHERE lower(artist)=lower(?) AND lower(title)=lower(?)
                         AND lower(diff)=lower(?) LIMIT 1""",
                    (artist, title, diff),
                ).fetchone()
                if row and row[0]:
                    return str(row[0])
        except sqlite3.Error:
            return ""
        return ""

    def _load_top_maps(self, force: bool = False) -> None:
        tree = getattr(self, "top_tree", None)
        if tree is None:
            return
        if str(self.config.custom_server_url or "").strip():
            tree.delete(*tree.get_children())
            self._top_map_md5 = {}
            tree.tag_configure("muted", foreground=MUTED)
            tree.insert(
                "", "end",
                values=(
                    "",
                    "Для приватного сервера нет статистики топ-карт",
                    "",
                ),
                tags=("muted",),
            )
            self._set_top_source("приватный сервер · нет данных")
            return
        user_id = self._current_osu_user_id()
        profile_user = self.profile_user
        profile_changed = (
            force
            or profile_user.casefold() != self._top_maps_profile_user.casefold()
        )
        if profile_changed:
            self._top_maps_profile_user = profile_user
            self._top_maps_cache = None
            self._top_maps_fetched_at = 0.0
            self._top_maps_retry_at = 0.0
            self._top_maps_user_id = ""
            self._top_maps_loading = False
            tree.delete(*tree.get_children())
            self._top_map_md5 = {}
            self._set_top_source("загружаю с Bancho…")
        now = time.time()
        if (
            not force
            and self._top_maps_cache is not None
            and self._top_maps_user_id == user_id
            and now - self._top_maps_fetched_at < 600
        ):
            self._render_top_maps_online(self._top_maps_cache)
            return
        if not profile_changed:
            self._render_top_maps_local()
        if not user_id:
            if not profile_changed:
                self._set_top_source("локальная база")
            return
        if self._top_maps_loading and self._top_maps_user_id == user_id:
            return
        if now < self._top_maps_retry_at and self._top_maps_user_id == user_id:
            if not profile_changed:
                self._set_top_source("локальная база")
            return
        self._top_maps_loading = True
        self._top_maps_user_id = user_id
        self._set_top_source("загружаю с Bancho…")
        threading.Thread(
            target=self._fetch_top_maps_bg, args=(user_id,), daemon=True
        ).start()

    def _fetch_top_maps_bg(self, user_id: str) -> None:
        try:
            maps = fetch_most_played(user_id, 50)
            self.out_queue.put((
                "top_maps_online",
                {"user_id": user_id, "maps": maps},
            ))
        except Exception as exc:  # noqa: BLE001
            self.out_queue.put((
                "top_maps_error",
                {"user_id": user_id, "error": str(exc)},
            ))

    def _render_top_maps_local(self) -> None:
        tree = self.top_tree
        tree.delete(*tree.get_children())
        self._top_map_md5 = {}
        for index, row in enumerate(self.db.top_maps(50), start=1):
            label = self._map_label(
                row["artist"], row["title"], row["md5"]
            )
            diff = clean_text(row["diff"])
            if diff:
                label += f" [{diff}]"
            iid = tree.insert(
                "", "end", values=(index, label, fmt_int(row["plays"]))
            )
            md5 = str(row["md5"] or "")
            if md5:
                self._top_map_md5[iid] = md5
        self._set_top_source(
            i18n.tr("локальная база") + f" · {len(self._top_map_md5)}"
        )

    def _render_top_maps_online(
        self, maps: List[Dict[str, object]]
    ) -> None:
        tree = self.top_tree
        tree.delete(*tree.get_children())
        self._top_map_md5 = {}
        for index, item in enumerate(maps[:50], start=1):
            label = self._map_label(
                item.get("artist"), item.get("title"), ""
            )
            diff = clean_text(item.get("diff"))
            if diff:
                label += f" [{diff}]"
            count = int(item.get("count") or 0)
            iid = tree.insert(
                "", "end", values=(index, label, fmt_int(count))
            )
            md5 = self._find_local_md5(
                beatmap_id=int(item.get("beatmap_id") or 0),
                set_id=int(item.get("set_id") or 0),
                artist=str(item.get("artist") or ""),
                title=str(item.get("title") or ""),
                diff=str(item.get("diff") or ""),
            )
            if md5:
                self._top_map_md5[iid] = md5
        self._set_top_source(
            "с сайта Bancho" + f" · {min(len(maps), 50)}"
        )

    def _on_top_map_click(self, event) -> Optional[str]:
        iid = self.top_tree.identify_row(event.y)
        if not iid:
            return None
        md5 = self._top_map_md5.get(iid)
        if md5:
            self._show_map_summary(md5)
        else:
            self._set_status(
                "Карта не найдена в локальной базе", error=True
            )
        return "break"

    def _on_top_map_motion(self, event) -> None:
        iid = self.top_tree.identify_row(event.y)
        self.top_tree.configure(
            cursor="hand2" if iid in self._top_map_md5 else ""
        )

    def _update_month_legend(self) -> None:
        if not hasattr(self, "month_legend_local"):
            return
        def mark(style: str) -> str:
            return "■" if style == "bar" else "—"
        local_style = self.month_styles.get("local", "bar")
        official_style = self.month_styles.get("official", "bar")
        self.month_legend_local.configure(
            text=f"{mark(local_style)} scores.db"
        )
        custom_url = str(self.config.custom_server_url or "").strip()
        remote_name = "Bancho"
        if custom_url:
            value = (
                custom_url if "://" in custom_url
                else "https://" + custom_url
            )
            try:
                remote_name = (
                    urllib.parse.urlsplit(value).hostname or "сервер"
                )
            except ValueError:
                remote_name = "сервер"
        if official_style == "hidden":
            self.month_legend_official.configure(
                text=f"{remote_name} скрыт", fg=MUTED
            )
        else:
            self.month_legend_official.configure(
                text=f"{mark(official_style)} {remote_name}", fg=BLUE
            )

    def _month_series(self) -> List[tuple]:
        today = date.today()
        current_index = today.year * 12 + (today.month - 1)
        keys = set(self.month_counts) | set(self.official_month_counts)
        start_index = current_index - 11
        end_index = current_index
        for key in keys:
            try:
                year, month = (int(part) for part in key.split("-", 1))
            except (ValueError, TypeError):
                continue
            index = year * 12 + (month - 1)
            start_index = min(start_index, index)
            end_index = max(end_index, index)

        series = []
        self.month_keys = []
        for index in range(start_index, end_index + 1):
            year, month_zero = divmod(index, 12)
            month = month_zero + 1
            key = f"{year:04d}-{month:02d}"
            label = f"{MONTHS_SHORT[month - 1]} {year % 100:02d}"
            series.append((
                label,
                int(self.month_counts.get(key, 0)),
                int(self.official_month_counts.get(key, 0)),
            ))
            self.month_keys.append(key)
        return series

    def _on_chart_configure(self, event=None) -> None:
        width = int(
            getattr(event, "width", 0)
            or (self.chart.winfo_width() if hasattr(self, "chart") else 0)
        )
        height = int(
            getattr(event, "height", 0)
            or (self.chart.winfo_height() if hasattr(self, "chart") else 0)
        )
        if (width, height) == self._chart_canvas_size:
            return
        self._chart_canvas_size = (width, height)
        self._place_chart_baseline()
        self._draw_chart()

    def _place_chart_baseline(self) -> None:
        canvas = getattr(self, "chart", None)
        baseline = getattr(self, "chart_baseline", None)
        if canvas is None or baseline is None:
            return
        try:
            x = canvas.winfo_x() + 14
            y = canvas.winfo_y() + max(0, canvas.winfo_height() - 27)
            width = max(1, canvas.winfo_width() - 28)
            baseline.place(x=x, y=y, width=width, height=1)
            baseline.lift()
        except tk.TclError:
            pass

    def _draw_chart(self) -> None:
        canvas = self.chart
        self.chart_job = None
        width = canvas.winfo_width()
        height = canvas.winfo_height()
        if width < 100 or height < 60:
            if self.chart_job is None:
                self.chart_job = self.root.after(150, self._draw_chart)
            return

        canvas.delete("all")
        self._place_chart_baseline()
        try:
            view_start = self.chart.xview()[0]
        except tk.TclError:
            view_start = 0.0
        series = self._month_series()
        local_style = self.month_styles.get("local", "bar")
        official_style = self.month_styles.get("official", "bar")

        def visible_values():
            for _, local, official in series:
                if local_style != "hidden":
                    yield local
                if official_style != "hidden":
                    yield official

        max_value = max(visible_values(), default=0)
        if not series or max_value == 0:
            self.chart_baseline.place_forget()
            canvas.create_text(
                width / 2, height / 2, text="Пока нет сыгранных карт",
                fill=MUTED, font=("Segoe UI", 9),
            )
            return

        left = 14
        view_w = max(1, width - 28)
        bar_w = 24.0
        if len(series) <= 1:
            visible_n = 1
            slot = view_w
            scroll_width = width
        else:
            max_visible = max(2, int((view_w - bar_w) // 38) + 1)
            if len(series) <= max_visible:
                visible_n = len(series)
                slot = (view_w - bar_w) / (len(series) - 1)
                scroll_width = width
            else:
                visible_n = max_visible
                slot = (view_w - bar_w) / (visible_n - 1)
                scroll_width = max(
                    width, int(14 + (len(series) - 1) * slot + bar_w + 14)
                )
        center0 = left + bar_w / 2
        plot_right = center0 + slot * (len(series) - 1) + bar_w / 2
        top, bottom = 26, height - 27
        plot_h = max(1, bottom - top)
        self.chart_layout = (center0, slot, plot_right)
        canvas.configure(scrollregion=(0, 0, scroll_width, height))
        if not self.chart_scrolled:
            canvas.xview_moveto(1.0)
            self.chart_scrolled = True
        else:
            canvas.xview_moveto(view_start)

        label_step = 2 if slot < 46 else 1
        label_offset = (len(series) - 1) % label_step

        official_points: List[Tuple[float, float, int]] = []
        local_points: List[Tuple[float, float, int]] = []
        local_labels: List[Tuple[float, float, int]] = []
        official_labels: List[Tuple[float, float, int]] = []

        def bar_height(value: int) -> float:
            return (value / max_value) * plot_h if max_value else 0.0

        for index, (label, value, official) in enumerate(series):
            x = center0 + slot * index
            local_h = bar_height(value)
            official_h = bar_height(official)

            # Синие столбцы osu! — позади, розовые той же ширины — сверху.
            local_label_y = (
                bottom - local_h - 7
                if (local_style == "bar" and value > 0)
                else None
            )
            official_label_y = (
                bottom - official_h - 7
                if (official_style == "bar" and official > 0)
                else None
            )
            if local_label_y is not None and official_label_y is not None:
                if (
                    abs(official_label_y - local_label_y) < 12
                    or official_label_y > local_label_y
                ):
                    official_label_y = min(
                        official_label_y, local_label_y - 12
                    )

            if official_style == "bar" and official > 0:
                canvas.create_rectangle(
                    x - bar_w / 2, bottom - official_h,
                    x + bar_w / 2, bottom,
                    fill=BLUE, outline="",
                )
                if official_label_y is not None:
                    official_labels.append((x, official_label_y, official))

            if local_style == "bar":
                if value > 0:
                    canvas.create_rectangle(
                        x - bar_w / 2, bottom - local_h,
                        x + bar_w / 2, bottom,
                        fill=PINK, outline="",
                    )
                    if local_label_y is not None:
                        local_labels.append((x, local_label_y, value))
                elif official_style != "bar":
                    canvas.create_line(
                        x - bar_w / 2, bottom, x + bar_w / 2, bottom,
                        fill=TRACK
                    )
            elif local_style == "line" and value > 0:
                local_points.append((x, bottom - local_h, value))

            if official_style == "line" and official > 0:
                official_points.append((x, bottom - official_h, official))

            if (index - label_offset) % label_step == 0:
                canvas.create_text(
                    x, bottom + 13, text=label,
                    fill=MUTED, font=("Segoe UI", 7),
                )

        if len(official_points) >= 2:
            coords = []
            for x, y, _ in official_points:
                coords.extend((x, y))
            canvas.create_line(*coords, fill=BLUE, width=2)
        for x, y, _ in official_points:
            canvas.create_oval(
                x - 3, y - 3, x + 3, y + 3,
                fill=BLUE, outline=CARD, width=1,
            )

        if len(local_points) >= 2:
            coords = []
            for x, y, _ in local_points:
                coords.extend((x, y))
            canvas.create_line(*coords, fill=PINK, width=2)
        for x, y, _ in local_points:
            canvas.create_oval(
                x - 3, y - 3, x + 3, y + 3,
                fill=PINK, outline=CARD, width=1,
            )

        for x, y, value in local_labels:
            canvas.create_text(
                x, y, text=str(value),
                fill=VALUE_TEXT, font=("Segoe UI", 7),
            )
        for x, y, value in official_labels:
            canvas.create_text(
                x, y, text=str(value),
                fill=BLUE, font=("Segoe UI", 7),
            )

    def _apply_quality_period(self, event=None) -> None:
        try:
            days = int(str(self.quality_period_var.get()).strip())
        except (TypeError, ValueError):
            self.quality_period_var.set(str(self.quality_days))
            return
        days = max(1, min(3650, days))
        self.quality_period_var.set(str(days))
        if days == self.quality_days:
            return
        self.quality_days = days
        self.config.quality_days = days
        try:
            save_config(self.config_path, self.config)
        except OSError:
            pass
        self._load_quality()

    def _apply_quality_od(self, event=None) -> None:
        try:
            value = float(
                str(self.quality_od_var.get()).strip().replace(",", ".")
            )
        except (TypeError, ValueError):
            self.quality_od_var.set(f"{self.target_od:g}")
            return
        value = max(0.0, min(10.0, value))
        self.quality_od_var.set(f"{value:g}")
        if abs(value - self.target_od) < 1e-9:
            return
        self.target_od = value
        self.config.target_od = value
        try:
            save_config(self.config_path, self.config)
        except OSError:
            pass
        self.db.set_meta("target_od", f"{value:g}")
        self._set_status(f"Пересчитываю аккураси при OD {value:g}…")
        self.root.update_idletasks()
        self.db.reset_accuracy_od8()
        count = self.db.backfill_od8(value)
        self._set_status(
            f"Аккураси при OD {value:g} пересчитана: {fmt_int(count)} игр"
        )
        self._refresh_all()

    def _on_quality_mod_toggle(self, name: str) -> None:
        variable = self.quality_mod_vars.get(name)
        if variable is None:
            return
        if name == "NM":
            for key, item in self.quality_mod_vars.items():
                if key != "NM":
                    item.set(False)
        elif variable.get():
            no_mod = self.quality_mod_vars.get("NM")
            if no_mod is not None:
                no_mod.set(False)
        self._load_quality()

    def _quality_filter_values(self) -> Dict[str, object]:
        try:
            mode = int(self.quality_mode_filter_var.get())
        except (TypeError, ValueError, tk.TclError):
            mode = -1
        mods = [
            name for name, variable in self.quality_mod_vars.items()
            if variable.get()
        ]
        stars = str(self.quality_stars_var.get())
        stars_min = None
        stars_max = None
        if stars == "<4":
            stars_max = 4.0
        elif stars == "4-5":
            stars_min, stars_max = 4.0, 5.0
        elif stars == "5-6":
            stars_min, stars_max = 5.0, 6.0
        elif stars == "6+":
            stars_min = 6.0
        return {
            "mode": None if mode < 0 else mode,
            "mods": mods,
            "completed_only": bool(self.quality_completed_only_var.get()),
            "live_only": bool(self.quality_live_only_var.get()),
            "stars_min": stars_min,
            "stars_max": stars_max,
        }

    def _quality_filters_active(self) -> bool:
        try:
            mode = int(self.quality_mode_filter_var.get())
        except (TypeError, ValueError, tk.TclError):
            mode = -1
        if mode >= 0:
            return True
        if any(variable.get() for variable in self.quality_mod_vars.values()):
            return True
        if self.quality_completed_only_var.get():
            return True
        if self.quality_live_only_var.get():
            return True
        return str(self.quality_stars_var.get()) != "all"

    def _update_quality_filter_button(self) -> None:
        text = i18n.tr("Фильтры")
        if self._quality_filters_active():
            text += " •"
        text += " ▾"
        try:
            self.quality_filters_button.configure(text=text)
        except (AttributeError, tk.TclError):
            pass

    def _load_quality(self) -> None:
        if not hasattr(self, "quality_vars"):
            return
        ranked_only = bool(self.quality_ranked_only_var.get())
        quality_filters = self._quality_filter_values()
        if self.config.quality_ranked_only != ranked_only:
            self.config.quality_ranked_only = ranked_only
            self.config.data["quality_ranked_only"] = ranked_only
            try:
                save_config(self.config_path, self.config)
            except OSError:
                pass
        if self.quality_mode == "month":
            today = date.today()
            start = today.replace(day=1)
            raw_rows = [
                dict(row)
                for row in self.db.quality_days_range(
                    start.isoformat(), today.isoformat(), ranked_only,
                    filters=quality_filters,
                )
            ]
            by_day = {str(row["day"]): row for row in raw_rows}
            rows = []
            current = start
            while current <= today:
                key = current.isoformat()
                rows.append(
                    by_day.get(key, {
                        "day": key,
                        "plays": 0,
                        "maps": 0,
                        "failed": 0,
                        "hit_rate": None,
                        "accuracy": None,
                        "accuracy_od8": None,
                        "ur": None,
                        "best_pp": None,
                    })
                )
                current += timedelta(days=1)
            stats = self.db.quality_stats_range(
                start.isoformat(), today.isoformat(), ranked_only,
                filters=quality_filters,
            )
        else:
            rows = [
                dict(row)
                for row in self.db.quality_days(
                    self.quality_days, ranked_only,
                    filters=quality_filters,
                )
            ]
            rows.reverse()
            stats = self.db.quality_stats(
                self.quality_days, ranked_only, filters=quality_filters
            )
        self.quality_data = rows
        self.quality_stats = stats

        def percent(value):
            return f"{float(value):.1f}%" if value is not None else "—"

        self.quality_vars["hit"].set(percent(stats.get("hit_rate")))
        use_od8 = bool(self.od8_var.get())
        if use_od8:
            self.quality_vars["acc"].set(percent(stats.get("accuracy_od8")))
            self.quality_caption_vars["acc"].set(f"Аккураси · ≈ OD {self.target_od:g}")
        else:
            self.quality_vars["acc"].set(percent(stats.get("accuracy")))
            self.quality_caption_vars["acc"].set("Аккураси (фактическая)")
        acc_subtitle = self.quality_chart_subtitles.get("acc")
        if acc_subtitle is not None:
            acc_subtitle.configure(
                text=f"оценка при OD {self.target_od:g}"
                if use_od8 else "с весом 100 и 50"
            )
        if self.quality_mode == "month":
            self.quality_period_spin.pack_forget()
            self.quality_period_value_label.configure(
                text=(
                    f"{len(rows)} "
                    f"{plural(len(rows), 'день', 'дня', 'дней')}"
                )
            )
            self.quality_period_value_label.pack(side="left")
            self.quality_period_caption_var.set("")
        else:
            self.quality_period_value_label.pack_forget()
            self.quality_period_spin.pack(side="left")
            self.quality_period_var.set(str(self.quality_days))
            self.quality_period_caption_var.set("игровых дней")
            try:
                self.quality_period_spin.configure(state="normal")
            except tk.TclError:
                pass
        ur = stats.get("ur")
        self.quality_vars["ur"].set(f"{float(ur):.0f}" if ur is not None else "—")
        pp = stats.get("best_pp")
        self.quality_vars["pp"].set(f"{float(pp):.0f}" if pp is not None else "—")

        self.today_highlights = self.db.today_highlights()
        self._update_highlights()
        self._draw_quality_charts()
        self._update_quality_filter_button()

        if self.live_started:
            self.live_status_var.set("live-трекер: работает")
        elif self.session_monitor is None and self.osu_dir:
            self.live_status_var.set("live-трекер: работает")
        else:
            self.live_status_var.set("live-трекер: выключен")

    def _update_highlights(self) -> None:
        highlights = self.today_highlights
        left: List[str] = []
        right: List[str] = []

        def map_text(row) -> str:
            text = self._map_label(row["artist"], row["title"], row["md5"])
            diff = clean_text(row["diff"])
            if diff:
                text += f" [{diff}]"
            if len(text) > 66:
                text = text[:65] + "…"
            return text

        row = highlights.get("accuracy")
        if row is not None:
            left.append(f"Лучшая аккураси: {map_text(row)} — {float(row['accuracy']):.2f}%")
        row = highlights.get("ur")
        if row is not None:
            left.append(f"Лучший UR: {map_text(row)} — {float(row['ur']):.1f}")
        row = highlights.get("pp")
        if row is not None:
            left.append(f"Лучший PP: {map_text(row)} — {float(row['pp']):.1f}")
        row = highlights.get("combo")
        if row is not None:
            right.append(f"Самое длинное комбо: {map_text(row)} — {fmt_int(row['combo'])}x")
        row = highlights.get("most_played")
        if row is not None:
            count = int(row["plays"])
            right.append(
                f"Чаще всего: {map_text(row)} — {fmt_int(count)} "
                f"{plural(count, 'игра', 'игры', 'игр')}"
            )

        today_metrics = self.db.day_metrics(date.today().isoformat())
        today_total = int(today_metrics.get("plays") or 0)
        today_failed = int(today_metrics.get("failed") or 0)
        if today_total:
            bits = [f"{fmt_int(today_total)} {plural(today_total, 'игра', 'игры', 'игр')}"]
            if today_metrics.get("hit_rate") is not None:
                bits.append(f"{float(today_metrics['hit_rate']):.1f}% попаданий")
            if today_metrics.get("accuracy") is not None:
                bits.append(f"{float(today_metrics['accuracy']):.1f}% аккураси")
            if today_metrics.get("ur") is not None:
                bits.append(f"UR {float(today_metrics['ur']):.0f}")
            if today_failed:
                bits.append(f"{today_failed} незавершённых")
            right.append("Сегодня: " + " · ".join(bits))
        else:
            left.append(
                "Сегодня пока нет завершённых игр"
                if today_total
                else "Сегодня пока нет записей"
            )
            if today_failed:
                right.append(f"Незавершённых попыток: {today_failed}")

        self.highlight_left.set("\n".join(left) or "—")
        self.highlight_right.set("\n".join(right) or "—")

    def _on_quality_canvas_configure(
        self, canvas: tk.Canvas, event=None
    ) -> None:
        width = int(
            getattr(event, "width", 0) or canvas.winfo_width()
        )
        height = int(
            getattr(event, "height", 0) or canvas.winfo_height()
        )
        size = (width, height)
        if getattr(canvas, "_quality_size", None) == size:
            return
        canvas._quality_size = size
        self._draw_quality_charts()

    def _draw_quality_charts(self) -> None:
        if not hasattr(self, "quality_canvases"):
            return
        self.quality_chart_job = None
        canvases = list(self.quality_canvases.values())
        if any(c.winfo_width() < 80 or c.winfo_height() < 40 for c in canvases):
            if self.quality_chart_job is None:
                self.quality_chart_job = self.root.after(150, self._draw_quality_charts)
            return

        data = self.quality_data
        self._draw_metric_line(
            self.quality_canvases["hit"],
            [(row["day"], row.get("hit_rate")) for row in data],
            PINK, 0, 100,
            "Попадания появятся после первых игр",
            kind="percent",
            style=self.chart_styles["hit"],
        )
        accuracy_key = "accuracy_od8" if self.od8_var.get() else "accuracy"
        self._draw_metric_line(
            self.quality_canvases["acc"],
            [(row["day"], row.get(accuracy_key)) for row in data],
            BLUE, 0, 100,
            "Аккураси появится после первых игр",
            kind="od8" if self.od8_var.get() else "percent",
            style=self.chart_styles["acc"],
        )

        ur_values = [float(row["ur"]) for row in data if row.get("ur") is not None]
        if ur_values:
            import math
            ur_max = max(50, int(math.ceil(max(ur_values) / 50.0) * 50))
        else:
            ur_max = 200
        self._draw_metric_line(
            self.quality_canvases["ur"],
            [(row["day"], row.get("ur")) for row in data],
            PURPLE, 0, ur_max,
            "UR появится после игры с live-трекером",
            kind="ur",
            style=self.chart_styles["ur"],
        )
        self._draw_reason_chart(self.quality_canvases["reasons"])

    def _draw_metric_line(
        self,
        canvas: tk.Canvas,
        series: Sequence[Tuple[str, Optional[float]]],
        color: str,
        minimum: float,
        maximum: float,
        empty_text: str,
        kind: str = "percent",
        style: str = "line",
    ) -> None:
        canvas.delete("all")
        canvas.chart_points = []
        canvas.chart_bars = []
        canvas.chart_bar_boxes = []
        canvas.chart_kind = kind
        width = canvas.winfo_width()
        height = canvas.winfo_height()
        if width < 80 or height < 40:
            return
        values = [float(value) for _, value in series if value is not None]
        if not values:
            canvas.create_text(
                width / 2, height / 2, text=empty_text,
                fill=MUTED, font=("Segoe UI", 8),
            )
            return

        left, right = 32, width - 8
        top, bottom = 8, height - 22
        plot_w = max(1, right - left)
        plot_h = max(1, bottom - top)

        for step in range(5):
            grid_value = minimum + (maximum - minimum) * step / 4
            y = bottom - plot_h * step / 4
            canvas.create_line(left, y, right, y, fill=GRID_SOFT)
            canvas.create_text(
                left - 4, y, text=f"{grid_value:.0f}",
                anchor="e", fill=MUTED, font=("Segoe UI", 7),
            )

        points: List[Optional[Tuple[float, float]]] = []
        point_data: List[Tuple[float, float, str, float]] = []
        count = len(series)
        slot = plot_w / count if count else 1.0
        if style == "bar":
            for index, (day, value) in enumerate(series):
                if value is None:
                    continue
                x = left + slot * (index + 0.5)
                ratio = (float(value) - minimum) / (maximum - minimum) if maximum > minimum else 0
                y = bottom - max(0.0, min(1.0, ratio)) * plot_h
                bar_width = min(26.0, max(4.0, slot * 0.55))
                canvas.create_rectangle(
                    x - bar_width / 2, y, x + bar_width / 2, bottom,
                    fill=color, outline="",
                )
                canvas.chart_bars.append(
                    (str(day), float(value), x, y)
                )
                canvas.chart_bar_boxes.append(
                    (
                        x - bar_width / 2,
                        y,
                        x + bar_width / 2,
                        bottom,
                        str(day),
                        float(value),
                    )
                )
                point_data.append((x, y, str(day), float(value)))
        else:
            for index, (day, value) in enumerate(series):
                if value is None:
                    points.append(None)
                    continue
                x = left + (plot_w * (index / (count - 1)) if count > 1 else plot_w / 2)
                ratio = (float(value) - minimum) / (maximum - minimum) if maximum > minimum else 0
                y = bottom - max(0.0, min(1.0, ratio)) * plot_h
                points.append((x, y))
                point_data.append((x, y, str(day), float(value)))

            previous = None
            for point in points:
                if point is not None and previous is not None:
                    canvas.create_line(
                        previous[0], previous[1], point[0], point[1],
                        fill=color, width=2,
                    )
                previous = point
            for point in points:
                if point is not None:
                    canvas.create_oval(
                        point[0] - 2.5, point[1] - 2.5,
                        point[0] + 2.5, point[1] + 2.5,
                        fill=color, outline="",
                    )
        canvas.chart_points = point_data

        if series:
            step = max(1, (len(series) - 1) // 5)
            indexes = list(range(0, len(series), step))
            if indexes[-1] != len(series) - 1:
                indexes.append(len(series) - 1)
            for index in indexes:
                try:
                    label = format_day_short(series[index][0])[:5]
                except Exception:
                    label = ""
                if style == "bar":
                    x = left + slot * (index + 0.5)
                    anchor = "center"
                else:
                    x = left + (plot_w * (index / (len(series) - 1)) if len(series) > 1 else plot_w / 2)
                    anchor = "center"
                    if index == 0:
                        x, anchor = left, "w"
                    elif index == len(series) - 1:
                        x, anchor = right, "e"
                canvas.create_text(
                    x, bottom + 11, text=label,
                    fill=MUTED, font=("Segoe UI", 7), anchor=anchor,
                )

    def _chart_tooltip_text(
        self, label: object, value: float, kind: str, day: bool = True
    ) -> str:
        if day:
            try:
                label = format_day_short(str(label), True)
            except Exception:
                label = str(label)
        if kind == "ur":
            return f"{label} · UR {value:.0f}"
        if kind == "od8":
            return f"{label} · ≈ OD {self.target_od:g}: {value:.1f}%"
        if kind == "count":
            return f"{label}: {fmt_int(value)}"
        return f"{label} · {value:.1f}%"

    def _on_chart_hover(self, canvas: tk.Canvas, event) -> None:
        boxes = getattr(canvas, "chart_bar_boxes", None)
        if boxes:
            for left, top, right, bottom, label, value in boxes:
                if (
                    left - 2 <= event.x <= right + 2
                    and top - 2 <= event.y <= bottom + 2
                ):
                    kind = getattr(canvas, "chart_kind", "percent")
                    self._show_canvas_tooltip(
                        canvas,
                        (left + right) / 2,
                        top,
                        self._chart_tooltip_text(label, float(value), kind),
                    )
                    return
            canvas.delete("hover_tip")
            return
        bars = getattr(canvas, "chart_bars", None)
        points = getattr(canvas, "chart_points", None)
        if not points and bars:
            best_bar = min(bars, key=lambda item: abs(item[2] - event.x))
            if abs(best_bar[2] - event.x) > 45:
                canvas.delete("hover_tip")
                return
            label, value, x, y = best_bar
            kind = getattr(canvas, "chart_kind", "count")
            self._show_canvas_tooltip(
                canvas, x, y,
                self._chart_tooltip_text(label, float(value), kind, day=False),
            )
            return
        if not points:
            canvas.delete("hover_tip")
            return
        best = None
        best_distance = None
        for point in points:
            dx = point[0] - event.x
            dy = point[1] - event.y
            distance = dx * dx + dy * dy
            if best_distance is None or distance < best_distance:
                best = point
                best_distance = distance
        if best is None or best_distance is None or best_distance > 15 * 15:
            canvas.delete("hover_tip")
            return
        kind = getattr(canvas, "chart_kind", "percent")
        self._show_canvas_tooltip(
            canvas,
            best[0],
            best[1],
            self._chart_tooltip_text(best[2], float(best[3]), kind),
        )

    def _show_canvas_tooltip(
        self, canvas: tk.Canvas, x: float, y: float, text: str
    ) -> None:
        canvas.delete("hover_tip")
        text_id = canvas.create_text(
            0, 0, text=text, anchor="nw", fill=TEXT,
            font=("Segoe UI", 8), tags=("hover_tip",),
        )
        bbox = canvas.bbox(text_id)
        if bbox is None:
            return
        text_width = bbox[2] - bbox[0]
        text_height = bbox[3] - bbox[1]
        canvas_width = canvas.winfo_width()
        canvas_height = canvas.winfo_height()
        view_left = canvas.canvasx(0)
        view_right = canvas.canvasx(canvas_width)
        tx = x + 10
        ty = y - text_height - 10
        if tx + text_width + 8 > view_right:
            tx = x - text_width - 10
        if tx < view_left + 2:
            tx = view_left + 2
        if ty < 2:
            ty = y + 10
        if ty + text_height + 4 > canvas_height:
            ty = max(2, canvas_height - text_height - 4)
        canvas.coords(text_id, tx, ty)
        bbox = canvas.bbox(text_id)
        if bbox is None:
            return
        rect_id = canvas.create_rectangle(
            bbox[0] - 4, bbox[1] - 2, bbox[2] + 4, bbox[3] + 2,
            fill=TOOLTIP_BG, outline=TOOLTIP_BORDER, tags=("hover_tip",),
        )
        canvas.tag_lower(rect_id, text_id)

    def _draw_reason_chart(self, canvas: tk.Canvas) -> None:
        canvas.delete("all")
        width = canvas.winfo_width()
        height = canvas.winfo_height()
        if width < 80 or height < 40:
            return
        stats = self.quality_stats
        entries = [
            ("Промахи", int(stats.get("misses") or 0), RED),
            ("Слайдер-\nбрейки",
             int(stats.get("slider_breaks") or 0), ORANGE),
            ("Ранние\n100/50", int(stats.get("early_hits") or 0), BLUE),
            ("Поздние\n100/50", int(stats.get("late_hits") or 0), PURPLE),
        ]
        maximum = max(value for _, value, _ in entries)
        canvas.chart_kind = "count"
        canvas.chart_bars = []
        canvas.chart_bar_boxes = []
        if maximum <= 0:
            canvas.create_text(
                width / 2, height / 2,
                text="Пока нет данных о причинах",
                fill=MUTED, font=("Segoe UI", 8),
            )
            return

        left, right = 18, width - 10
        top, bottom = 14, height - 30
        plot_h = max(1, bottom - top)
        slot = (right - left) / len(entries)
        bar_w = min(56, slot * 0.55)
        canvas.create_line(left, bottom, right, bottom, fill=GRID_SOFT)
        for index, (label, value, color) in enumerate(entries):
            x = left + slot * (index + 0.5)
            bar_h = plot_h * value / maximum
            if value > 0:
                canvas.create_rectangle(
                    x - bar_w / 2, bottom - bar_h,
                    x + bar_w / 2, bottom,
                    fill=color, outline="",
                )
                canvas.create_text(
                    x, bottom - bar_h - 7, text=fmt_int(value),
                    fill=VALUE_TEXT, font=("Segoe UI", 7),
                )
            else:
                canvas.create_line(
                    x - bar_w / 2, bottom, x + bar_w / 2, bottom, fill=TRACK
                )
            canvas.chart_bars.append(
                (i18n.tr(label.replace("\n", " ")), value, x,
                 bottom - bar_h - 10)
            )
            canvas.create_text(
                x, bottom + 14, text=i18n.tr(label),
                fill=MUTED, font=("Segoe UI", 7), justify="center",
            )

    def _on_chart_wheel(self, event) -> None:
        if not getattr(event, "delta", 0):
            return
        step = -1 if event.delta > 0 else 1
        self.chart.xview_scroll(step * 3, "units")

    def _month_index_at(self, x: int) -> Optional[int]:
        if not self.month_keys or self.chart_layout is None:
            return None
        center0, slot, right = self.chart_layout
        canvas_x = self.chart.canvasx(x)
        if canvas_x < center0 - slot / 2 or canvas_x > right + slot / 2:
            return None
        index = int(round((canvas_x - center0) / slot))
        return index if 0 <= index < len(self.month_keys) else None

    def _on_month_hover(self, event) -> None:
        index = self._month_index_at(event.x)
        if index is None:
            self.chart.configure(cursor="")
            self.chart.delete("hover_tip")
            return
        key = self.month_keys[index]
        count = int(self.month_counts.get(key, 0))
        show_official = self.month_styles.get("official", "bar") != "hidden"
        official = int(self.official_month_counts.get(key, 0)) if show_official else 0
        if count <= 0 and official <= 0:
            self.chart.configure(cursor="")
            self.chart.delete("hover_tip")
            return
        self.chart.configure(cursor="hand2")

        keys = []
        for item in self.month_keys:
            local_value = int(self.month_counts.get(item, 0))
            official_value = (
                int(self.official_month_counts.get(item, 0))
                if show_official else 0
            )
            keys.append(max(local_value, official_value))
        maximum = max(keys) if keys else 0
        if self.chart_layout is None:
            return
        center0, slot, right = self.chart_layout
        height = self.chart.winfo_height()
        top, bottom = 26, height - 27
        plot_h = max(1, bottom - top)
        x = center0 + slot * index
        peak = max(count, official)
        y = bottom - (plot_h * peak / maximum if maximum else 0) - 12
        try:
            year, month = (int(part) for part in key.split("-", 1))
            title = f"{MONTHS_NOMINATIVE[month - 1]} {year}"
        except (ValueError, IndexError):
            title = key
        lines = [title, f"scores.db: {fmt_int(count)}"]
        if official > 0:
            lines.append(f"osu!: {fmt_int(official)}")
        self._show_canvas_tooltip(self.chart, x, y, "\n".join(lines))

    def _on_month_click(self, event) -> None:
        index = self._month_index_at(event.x)
        if index is None:
            return
        key = self.month_keys[index]
        if self.month_counts.get(key, 0) <= 0:
            return
        self.chart.delete("hover_tip")
        self._show_month_summary(key)

    def _show_month_summary(self, month: str) -> None:
        summary = self.db.month_summary(month)
        days = self.db.month_days(month)
        top_maps = self.db.month_top_maps(month, 12)
        if not summary or int(summary.get("attempts") or 0) == 0:
            return

        nominative = MONTHS_NOMINATIVE
        try:
            year, month_number = (int(part) for part in month.split("-", 1))
            title = f"{nominative[month_number - 1]} {year}"
        except (ValueError, IndexError):
            title = month

        attempts = int(summary.get("attempts") or 0)
        active_days = int(summary.get("days") or 0)
        maps = int(summary.get("maps") or 0)
        failed = int(summary.get("failed") or 0)
        subtitle = (
            f"{fmt_int(attempts)} {plural(attempts, 'попытка', 'попытки', 'попыток')} · "
            f"{fmt_int(active_days)} {plural(active_days, 'день', 'дня', 'дней')} · "
            f"{fmt_int(maps)} {plural(maps, 'карта', 'карты', 'карт')}"
        )
        if failed:
            subtitle += f" · {fmt_int(failed)} незавершённых"

        window = self._detail_window("Месяц", 1080, 640)
        self._detail_header(window, title, subtitle)
        body = tk.Frame(window, bg=BG)
        body.pack(fill="both", expand=True, padx=12, pady=(10, 8))

        def number(value, digits=1, suffix=""):
            if value is None:
                return "—"
            return f"{float(value):.{digits}f}{suffix}"

        self._metric_row(body, [
            (fmt_int(attempts), "попыток"),
            (fmt_int(active_days), "дней"),
            (fmt_int(maps), "карт"),
            (number(summary.get("accuracy"), 2, "%"), "аккураси"),
            ("≈ " + number(summary.get("accuracy_od8"), 2, "%"),
             f"аккураси при OD {self.target_od:g}"),
            (number(summary.get("ur"), 0), "средний UR"),
            (number(summary.get("best_pp"), 1), "лучший PP за попытку"),
        ])

        content = tk.Frame(body, bg=BG)
        content.pack(fill="both", expand=True, pady=(8, 0))
        content.columnconfigure(0, weight=3)
        content.columnconfigure(1, weight=2)
        content.rowconfigure(0, weight=1)

        days_card = tk.Frame(content, bg=CARD, highlightbackground=BORDER, highlightthickness=1)
        days_card.grid(row=0, column=0, sticky="nsew", padx=(0, 5))
        tk.Label(
            days_card, text="Дни", bg=CARD, fg=TEXT,
            font=("Segoe UI Semibold", 10), anchor="w",
        ).pack(fill="x", padx=12, pady=(7, 2))
        days_tree = ttk.Treeview(
            days_card,
            columns=("plays", "miss", "maps", "acc", "od8", "ur", "pp"),
            show="tree headings",
            selectmode="browse",
        )
        days_tree.column("#0", width=130, minwidth=110, stretch=True, anchor="w")
        days_tree.column("plays", width=50, minwidth=44, stretch=False, anchor="center")
        days_tree.column("miss", width=55, minwidth=48, stretch=False, anchor="center")
        days_tree.column("maps", width=50, minwidth=44, stretch=False, anchor="center")
        days_tree.column("acc", width=55, minwidth=48, stretch=False, anchor="center")
        days_tree.column("od8", width=60, minwidth=52, stretch=False, anchor="center")
        days_tree.column("ur", width=50, minwidth=44, stretch=False, anchor="center")
        days_tree.column("pp", width=52, minwidth=46, stretch=False, anchor="center")
        days_tree.pack(fill="both", expand=True, padx=(6, 0), pady=(0, 6))
        days_scroll = ttk.Scrollbar(days_card, orient="vertical", command=days_tree.yview)
        days_scroll.place(relx=1.0, rely=0.15, relheight=0.78, anchor="ne")
        days_tree.configure(yscrollcommand=days_scroll.set)

        days_data = [dict(row) for row in days]
        days_state = {"key": "date", "desc": False}

        def days_value(row):
            key = days_state["key"]
            if key == "#0":
                return str(row.get("day") or "")
            if key in ("plays", "maps"):
                return int(row.get(key) or 0)
            if key == "miss":
                return int(row.get("misses") or 0)
            if key == "acc":
                value = row.get("accuracy")
                return float(value) if value is not None else -1.0
            if key == "od8":
                value = row.get("accuracy_od8")
                return float(value) if value is not None else -1.0
            if key == "ur":
                value = row.get("ur")
                return float(value) if value is not None else -1.0
            value = row.get("best_pp")
            return float(value) if value is not None else -1.0

        def days_update_headings():
            labels = {
                "#0": "Дата", "plays": "Игр", "miss": "Миссы", "maps": "Карт",
                "acc": "Акк.", "od8": f"≈OD{self.target_od:g}",
                "ur": "UR", "pp": "PP",
            }
            display: Dict[str, str] = {}
            for column, text in labels.items():
                if column == days_state["key"]:
                    text += "  ▼ " if days_state["desc"] else "  ▲ "
                display[column] = text
                days_tree.heading(
                    column, text=text,
                    command=lambda c=column: days_sort(c),
                )
            self._fit_heading_widths(days_tree, display)

        def days_sort(column):
            if days_state["key"] == column:
                days_state["desc"] = not days_state["desc"]
            else:
                days_state["key"] = column
                days_state["desc"] = column != "#0"
            days_populate()

        def days_populate():
            days_tree.delete(*days_tree.get_children())
            for row in sorted(
                days_data, key=days_value, reverse=days_state["desc"]
            ):
                day = str(row["day"])
                failed_day = int(row["failed"] or 0)
                text = format_day_short(day, True)
                if failed_day:
                    text += f"  ✕{failed_day}"
                acc = row["accuracy"]
                od8 = row["accuracy_od8"]
                ur = row["ur"]
                pp = row["best_pp"]
                days_tree.insert(
                    "", "end", iid=day, text=text,
                    values=(
                        fmt_int(int(row["plays"] or 0)),
                        fmt_int(int(row.get("misses") or 0)),
                        fmt_int(int(row["maps"] or 0)),
                        f"{float(acc):.1f}%" if acc is not None else "—",
                        f"{float(od8):.1f}%" if od8 is not None else "—",
                        f"{float(ur):.0f}" if ur is not None else "—",
                        f"{float(pp):.0f}" if pp is not None else "—",
                    ),
                )
            days_update_headings()

        days_populate()
        days_tree.bind(
            "<Double-1>",
            lambda event: self._open_day_from_month(window, days_tree),
        )

        top_card = tk.Frame(content, bg=CARD, highlightbackground=BORDER, highlightthickness=1)
        top_card.grid(row=0, column=1, sticky="nsew", padx=(5, 0))
        tk.Label(
            top_card, text="Топ карт месяца", bg=CARD, fg=TEXT,
            font=("Segoe UI Semibold", 10), anchor="w",
        ).pack(fill="x", padx=12, pady=(7, 2))
        top_tree = ttk.Treeview(
            top_card,
            columns=("plays", "pp"),
            show="tree headings",
            selectmode="browse",
        )
        top_tree.heading("#0", text="Карта")
        top_tree.heading("plays", text="Игр")
        top_tree.heading("pp", text="PP")
        top_tree.column("#0", width=300, minwidth=180, stretch=True, anchor="w")
        top_tree.column("plays", width=48, minwidth=42, stretch=False, anchor="center")
        top_tree.column("pp", width=55, minwidth=48, stretch=False, anchor="center")
        top_tree.pack(fill="both", expand=True, padx=(6, 0), pady=(0, 6))
        top_scroll = ttk.Scrollbar(top_card, orient="vertical", command=top_tree.yview)
        top_scroll.place(relx=1.0, rely=0.15, relheight=0.78, anchor="ne")
        top_tree.configure(yscrollcommand=top_scroll.set)
        top_tree.bind(
            "<Double-1>",
            lambda event: self._open_map_from_month(top_tree),
        )

        top_data = [dict(row) for row in top_maps]
        top_state = {"key": "plays", "desc": True}

        def top_value(row):
            key = top_state["key"]
            if key == "#0":
                return self._map_label(
                    row.get("artist"), row.get("title"), row.get("md5")
                ).casefold()
            if key == "plays":
                return int(row.get("plays") or 0)
            value = row.get("best_pp")
            return float(value) if value is not None else -1.0

        def top_update_headings():
            labels = {"#0": "Карта", "plays": "Игр", "pp": "PP"}
            display: Dict[str, str] = {}
            for column, text in labels.items():
                if column == top_state["key"]:
                    text += "  ▼ " if top_state["desc"] else "  ▲ "
                display[column] = text
                top_tree.heading(
                    column, text=text,
                    command=lambda c=column: top_sort(c),
                )
            self._fit_heading_widths(top_tree, display)

        def top_sort(column):
            if top_state["key"] == column:
                top_state["desc"] = not top_state["desc"]
            else:
                top_state["key"] = column
                top_state["desc"] = column != "#0"
            top_populate()

        def top_populate():
            top_tree.delete(*top_tree.get_children())
            for row in sorted(
                top_data, key=top_value, reverse=top_state["desc"]
            ):
                label = self._map_label(row["artist"], row["title"], row["md5"])
                diff = clean_text(row["diff"])
                if diff:
                    label += f" [{diff}]"
                pp = row["best_pp"]
                top_tree.insert(
                    "", "end", iid=str(row["md5"]), text=label,
                    values=(
                        fmt_int(int(row["plays"] or 0)),
                        self._pp_label(pp, row.get("ranked_status")),
                    ),
                )
            top_update_headings()

        top_populate()

        footer = tk.Frame(body, bg=BG)
        footer.pack(fill="x", pady=(6, 0))
        tk.Label(
            footer, text="Двойной клик по дню — открыть его в основной таблице. "
                         "Двойной клик по карте — сводка по карте.",
            bg=BG, fg=MUTED, font=("Segoe UI", 8), anchor="w",
        ).pack(side="left")
        ttk.Button(footer, text="Закрыть", command=window.destroy).pack(side="right")

    def _open_day_from_month(self, window: tk.Toplevel, tree: ttk.Treeview) -> None:
        selection = tree.selection()
        if not selection:
            return
        day = selection[0]
        window.destroy()
        self.notebook.select(self.tab_days)
        if self.days_tree.exists(day):
            self.days_tree.selection_set(day)
            self.days_tree.see(day)
            self.selected_day = day
            self._load_day_details(day)

    def _open_map_from_month(self, tree: ttk.Treeview) -> None:
        selection = tree.selection()
        if selection:
            self._show_map_summary(selection[0])


    def _reload_all_maps(self) -> None:
        self._maps_filter_key = None
        self._fill_all_maps()

    def _on_search_change(self, event=None) -> None:
        if self.search_job is not None:
            self.root.after_cancel(self.search_job)
        self.search_job = self.root.after(150, self._fill_all_maps)

    def _clear_search(self) -> None:
        self.search_var.set("")
        for variable in self.maps_mod_vars.values():
            variable.set(False)
        self._update_maps_mod_tiles()
        self._hide_maps_mods_popup()
        self._fill_all_maps()

    def _toggle_maps_mod(self, name: str) -> None:
        self._cancel_maps_mods_hide()
        variable = self.maps_mod_vars.get(name)
        if variable is None:
            return
        selected = not bool(variable.get())
        if name == "NM":
            for item in self.maps_mod_vars.values():
                item.set(False)
            variable.set(selected)
        elif name == "DT":
            nc_var = self.maps_mod_vars.get("NC")
            if variable.get():
                variable.set(False)
                if nc_var is not None:
                    nc_var.set(True)
            elif nc_var is not None and nc_var.get():
                variable.set(False)
                nc_var.set(False)
            else:
                variable.set(True)
                if nc_var is not None:
                    nc_var.set(False)
            if variable.get() or (nc_var is not None and nc_var.get()):
                ht_var = self.maps_mod_vars.get("HT")
                if ht_var is not None:
                    ht_var.set(False)
            no_mod = self.maps_mod_vars.get("NM")
            if no_mod is not None:
                no_mod.set(False)
        else:
            variable.set(selected)
            if name == "HT" and selected:
                for key in ("DT", "NC"):
                    item = self.maps_mod_vars.get(key)
                    if item is not None:
                        item.set(False)
            no_mod = self.maps_mod_vars.get("NM")
            if no_mod is not None:
                no_mod.set(False)
        self._update_maps_mod_tiles()
        self._fill_all_maps()

    def _update_maps_mod_tiles(self) -> None:
        for name, tile in self.maps_mod_tiles.items():
            if name == "DT":
                nc_var = self.maps_mod_vars.get("NC")
                if nc_var is not None and nc_var.get():
                    active = True
                    photos = self.maps_mod_photos.get("NC")
                else:
                    variable = self.maps_mod_vars.get("DT")
                    active = bool(variable and variable.get())
                    photos = self.maps_mod_photos.get("DT")
            else:
                variable = self.maps_mod_vars.get(name)
                active = bool(variable and variable.get())
                photos = self.maps_mod_photos.get(name)
            if photos and photos[0] is not None and photos[1] is not None:
                try:
                    tile.configure(image=photos[0 if active else 1])
                except tk.TclError:
                    continue
        self._update_maps_mods_button()

    def _update_maps_mods_button(self) -> None:
        button = self.maps_mods_button
        if button is None:
            return
        text = i18n.tr("Моды")
        if any(
            variable.get() for variable in self.maps_mod_vars.values()
        ):
            text += " •"
        text += " ▾"
        try:
            button.configure(text=text)
        except tk.TclError:
            pass

    def _clear_maps_mods(self) -> None:
        for variable in self.maps_mod_vars.values():
            variable.set(False)
        self._update_maps_mod_tiles()
        self._fill_all_maps()

    def _cancel_maps_mods_show(self) -> None:
        job = self.maps_mods_show_job
        if job is not None:
            try:
                self.root.after_cancel(job)
            except tk.TclError:
                pass
            self.maps_mods_show_job = None

    def _cancel_maps_mods_hide(self, event=None) -> None:
        job = self.maps_mods_hide_job
        if job is not None:
            try:
                self.root.after_cancel(job)
            except tk.TclError:
                pass
            self.maps_mods_hide_job = None

    def _enable_maps_mods_hover(self) -> None:
        self._maps_mods_ready = True

    def _on_maps_mods_button_enter(self, event=None) -> None:
        self._cancel_maps_mods_hide()
        self._schedule_maps_mods_show(event)

    def _schedule_maps_mods_show(self, event=None) -> None:
        if not getattr(self, "_maps_mods_ready", False):
            return
        self._cancel_maps_mods_hide()
        popup = self.maps_mods_popup
        try:
            if popup is not None and popup.winfo_ismapped():
                return
        except tk.TclError:
            pass
        if self.maps_mods_show_job is not None:
            return
        self.maps_mods_show_job = self.root.after(
            25, self._show_maps_mods_popup
        )

    def _schedule_maps_mods_hide(self, event=None) -> None:
        self._cancel_maps_mods_show()
        self._cancel_maps_mods_hide()
        self.maps_mods_hide_job = self.root.after(
            160, self._hide_maps_mods_popup
        )

    def _show_maps_mods_popup(self) -> None:
        self._cancel_maps_mods_show()
        popup = self.maps_mods_popup
        button = self.maps_mods_button
        if popup is None or button is None:
            return
        try:
            if not popup.winfo_exists():
                return
            if not self.root.winfo_viewable():
                return
            if self.root.state() == "withdrawn":
                return
            if not button.winfo_ismapped():
                return
            cached_size = getattr(self, "_maps_mods_popup_size", None)
            if cached_size:
                width, height = cached_size
            else:
                popup.update_idletasks()
                width = popup.winfo_reqwidth()
                height = popup.winfo_reqheight()
                self._maps_mods_popup_size = (width, height)
            x = button.winfo_rootx() + button.winfo_width() - width
            y = button.winfo_rooty() + button.winfo_height() + 2
            screen_w = self.root.winfo_screenwidth()
            screen_h = self.root.winfo_screenheight()
            x = max(0, min(x, screen_w - width - 4))
            y = max(0, min(y, screen_h - height - 4))
            popup.geometry(f"+{x}+{y}")
            popup.deiconify()
            popup.lift()
        except tk.TclError:
            pass

    def _hide_maps_mods_popup(self) -> None:
        self._cancel_maps_mods_show()
        self._cancel_maps_mods_hide()
        popup = self.maps_mods_popup
        if popup is None:
            return
        try:
            popup.withdraw()
        except tk.TclError:
            pass

    def _toggle_maps_mods_popup(self) -> None:
        self._cancel_maps_mods_show()
        self._cancel_maps_mods_hide()
        popup = self.maps_mods_popup
        if popup is None:
            return
        try:
            visible = bool(popup.winfo_ismapped())
        except tk.TclError:
            visible = False
        if visible:
            self._hide_maps_mods_popup()
        else:
            self._show_maps_mods_popup()

    def _maps_mods_outside_click(self, event) -> None:
        popup = self.maps_mods_popup
        if popup is None:
            return
        try:
            if not popup.winfo_exists() or not popup.winfo_ismapped():
                return
            widget = event.widget
            if widget is self.maps_mods_button:
                return
            if widget.winfo_toplevel() is popup:
                return
        except tk.TclError:
            return
        self._hide_maps_mods_popup()

    def _on_maps_mods_root_focus_out(self, event=None) -> None:
        if event is not None and getattr(event, "widget", None) is not self.root:
            return
        popup = self.maps_mods_popup
        try:
            if popup is not None and popup.winfo_ismapped():
                px, py = self.root.winfo_pointerxy()
                widget = self.root.winfo_containing(px, py)
                if widget is not None and widget.winfo_toplevel() is popup:
                    return
        except tk.TclError:
            pass
        self._hide_maps_mods_popup()

    @staticmethod
    def _row_mod_masks(row: Dict[str, object]) -> List[int]:
        raw = str(row.get("mods_list") or "")
        masks: List[int] = []
        for part in raw.split(","):
            part = part.strip()
            if not part:
                continue
            try:
                masks.append(int(part))
            except ValueError:
                continue
        return masks

    @staticmethod
    def _mask_matches_filters(mask: int, selected_mods: List[str]) -> bool:
        for name in selected_mods:
            if name == "NM":
                continue
            if name == "DT":
                if not (mask & (1 << 6) or mask & (1 << 9)):
                    return False
            else:
                bit = MAPS_MOD_BITS.get(name)
                if not bit or not (mask & bit):
                    return False
        return True

    @staticmethod
    def _maps_mod_filter_args(
        selected_mods: List[str],
    ) -> Tuple[List[List[int]], bool, int]:
        """Группы битов для SQL и маска для расчёта звёзд."""
        if not selected_mods:
            return [], False, 0
        if selected_mods == ["NM"]:
            return [], True, 0
        groups: List[List[int]] = []
        mask = 0
        for name in selected_mods:
            if name == "NM":
                continue
            if name == "DT":
                groups.append([1 << 6, 1 << 9])
                mask |= 1 << 6
                continue
            bit = MAPS_MOD_BITS.get(name)
            if bit:
                groups.append([bit])
                mask |= bit
        return groups, False, mask

    def _modded_stars(
        self, md5: object, folder: object, osu_file: object, mods: int
    ) -> Optional[float]:
        mods = int(mods or 0)
        if mods <= 0 or not PP_AVAILABLE:
            return None
        cache_key = (str(md5 or ""), mods)
        if cache_key in self._mod_stars_cache:
            return self._mod_stars_cache[cache_key]
        songs_dir = Path(self.osu_dir) / "Songs"
        dir_key = str(songs_dir)
        if self._maps_star_calc is None or self._maps_star_dir != dir_key:
            self._maps_star_calc = PPCalculator(songs_dir)
            self._maps_star_dir = dir_key
        try:
            info = self._maps_star_calc.map_info(
                str(md5 or ""),
                str(folder or ""),
                str(osu_file or ""),
                mods,
            )
        except Exception:
            info = None
        stars = round(float(info[2]), 2) if info else None
        self._mod_stars_cache[cache_key] = stars
        return stars

    def _display_stars(self, row: Dict[str, object], filter_mask: int):
        base = row.get("stars")
        if not filter_mask:
            return base
        try:
            mods = int(row.get("best_mods") or filter_mask)
        except (TypeError, ValueError):
            mods = filter_mask
        stars = self._modded_stars(
            row.get("md5"), row.get("folder"), row.get("osu_file"), mods
        )
        return stars if stars is not None else base

    def _sort_all_maps(self, column: str) -> None:
        if self.sort_key == column:
            self.sort_desc = not self.sort_desc
        else:
            self.sort_key = column
            self.sort_desc = column in ("plays", "days", "first", "last", "acc", "pp")
        self._fill_all_maps()

    def _fill_all_maps(self) -> None:
        self.search_job = None
        raw_query = self.search_var.get().strip()
        tokens = [self._search_norm(part) for part in raw_query.split() if part.strip()]

        rows = self.all_maps_data
        selected_mods = [
            name for name, variable in self.maps_mod_vars.items()
            if variable.get()
        ]
        groups, no_mods, filter_mask = self._maps_mod_filter_args(
            selected_mods
        )
        filter_key = ("nm",) if no_mods else tuple(sorted(selected_mods))
        if filter_key != self._maps_filter_key:
            self._maps_filter_key = filter_key
            self._maps_filter_mask = filter_mask
            try:
                loaded = []
                norm = self._search_norm
                for raw_row in self.db.all_maps(groups, no_mods):
                    item = dict(raw_row)
                    stars = item.get("stars")
                    parts = [
                        item.get("artist"), item.get("artist_u"),
                        item.get("title"), item.get("title_u"),
                        item.get("diff"),
                        MODE_NAMES.get(int(item.get("mode") or 0), ""),
                    ]
                    if stars is not None:
                        parts.append(f"{float(stars):.2f}")
                    item["_search"] = norm(" ".join(str(p or "") for p in parts))
                    loaded.append(item)
                self.all_maps_data = loaded
            except sqlite3.Error as exc:
                self._set_status(
                    f"Ошибка фильтра модов: {exc}", error=True
                )
                self.all_maps_data = []
            rows = self.all_maps_data
        else:
            filter_mask = self._maps_filter_mask

        if tokens:
            rows = [
                row for row in rows
                if all(token in row.get("_search", "") for token in tokens)
            ]

        if filter_mask:
            try:
                self.maps_count_var.set("Считаю звёзды с модами…")
                self.root.update_idletasks()
            except tk.TclError:
                pass
        for row in rows:
            row["display_stars"] = self._display_stars(row, filter_mask)

        key = self.sort_key
        if key in ("plays", "days"):
            key_func = lambda row: int(row[key] or 0)
        elif key in ("acc", "pp"):
            if key == "acc":
                key_func = lambda row: float(
                    row.get("best_accuracy") or row.get("avg_accuracy") or -1
                )
            else:
                key_func = lambda row: float(row.get("best_pp") or -1)
        elif key == "map":
            key_func = lambda row: (
                str(row.get("artist") or "").casefold(),
                str(row.get("title") or "").casefold(),
            )
        elif key == "diff":
            def diff_key(row):
                stars = row.get("display_stars", row.get("stars"))
                try:
                    star_value = float(stars) if stars is not None else -1.0
                except (TypeError, ValueError):
                    star_value = -1.0
                return (star_value, str(row.get("diff") or "").casefold())
            key_func = diff_key
        elif key in ("first", "last"):
            field = "first_played" if key == "first" else "last_played"
            key_func = lambda row: str(row.get(field) or "")
        else:
            key_func = lambda row: str(row.get(key) or "")
        rows = sorted(rows, key=key_func, reverse=self.sort_desc)

        tree = self.maps_tree
        tree.delete(*tree.get_children())
        for index, row in enumerate(rows):
            tags = ("odd",) if index % 2 else ()
            if (
                self._highlighted_map_md5
                and str(row["md5"]) == self._highlighted_map_md5
            ):
                tags = ("highlighted",)
            accuracy = row.get("best_accuracy")
            if accuracy is None:
                accuracy = row.get("avg_accuracy")
            pp = row.get("best_pp")
            tree.insert(
                "",
                "end",
                iid=row["md5"],
                values=(
                    fmt_int(int(row["plays"])),
                    fmt_int(int(row["days"])),
                    self._map_label(row.get("artist"), row.get("title"), row["md5"]),
                    self._diff_label(
                        row.get("diff"), row.get("mode"),
                        row.get("display_stars", row.get("stars")),
                    ),
                    f"{float(accuracy):.1f}%" if accuracy is not None else "—",
                    self._pp_label(pp, row.get("ranked_status")),
                    format_day_short(str(row["first_played"])),
                    format_day_short(str(row["last_played"])),
                ),
                tags=tags,
            )

        total_plays = sum(int(row["plays"]) for row in rows)
        if tokens or selected_mods:
            text = (f"найдено {fmt_int(len(rows))} "
                    f"{plural(len(rows), 'карта', 'карты', 'карт')} · "
                    f"{fmt_int(total_plays)} игр")
        else:
            text = (f"{fmt_int(len(rows))} {plural(len(rows), 'карта', 'карты', 'карт')} · "
                    f"{fmt_int(total_plays)} игр")
        if selected_mods:
            text += (
                f" · {i18n.tr('Моды: ')}"
                f"{' + '.join(selected_mods)}"
            )
        self.maps_count_var.set(text)
        self._update_map_headings()

    def _update_map_headings(self) -> None:
        labels = {
            "plays": "Игр",
            "days": "Дней",
            "map": "Карта",
            "diff": "Сложность",
            "acc": "Акк.",
            "pp": "PP",
            "first": "Первый раз",
            "last": "Последний раз",
        }
        display: Dict[str, str] = {}
        for column, text in labels.items():
            if column == self.sort_key:
                text += "  ▼ " if self.sort_desc else "  ▲ "
            display[column] = text
            self.maps_tree.heading(
                column, text=text, command=lambda c=column: self._sort_all_maps(c)
            )
        self._fit_heading_widths(self.maps_tree, display)

    def _highlight_map_in_list(self, md5: str) -> None:
        tree = getattr(self, "maps_tree", None)
        if tree is None:
            return
        old = getattr(self, "_highlighted_map_md5", "")
        if old and old != md5 and tree.exists(old):
            try:
                idx = tree.index(old)
                tree.item(old, tags=("odd",) if idx % 2 else ())
            except tk.TclError:
                pass
        self._highlighted_map_md5 = str(md5 or "")
        if self._highlighted_map_md5 and tree.exists(self._highlighted_map_md5):
            try:
                tree.item(self._highlighted_map_md5, tags=("highlighted",))
                tree.selection_set(self._highlighted_map_md5)
                tree.focus(self._highlighted_map_md5)
                tree.see(self._highlighted_map_md5)
            except tk.TclError:
                pass

    def _open_selected_map_summary(self, event=None) -> None:
        selection = self.detail_tree.selection()
        if not selection:
            return
        iid = str(selection[0])
        if iid.startswith(("session:", "group:")):
            return
        day = str(getattr(self, "selected_day", "") or "")
        if iid.startswith(("sessionmap:", "sessionnow:")):
            parts = iid.split(":", 2)
            if len(parts) == 3 and parts[2]:
                self._highlight_map_in_list(parts[2])
                self._show_map_summary(parts[2], highlight_day=day)
            return
        self._highlight_map_in_list(iid)
        self._show_map_summary(iid, highlight_day=day)

    def _open_maps_tree_summary(self, event=None) -> None:
        selection = self.maps_tree.selection()
        if not selection:
            return
        md5 = str(selection[0])
        mods = 0
        if int(self._maps_filter_mask or 0):
            for row in self.all_maps_data:
                if str(row.get("md5")) == md5:
                    try:
                        mods = int(
                            row.get("best_mods") or self._maps_filter_mask
                        )
                    except (TypeError, ValueError):
                        mods = int(self._maps_filter_mask or 0)
                    break
        self._show_map_summary(md5, mods)


    def _detail_window(self, title: str, width: int, height: int) -> tk.Toplevel:
        window = tk.Toplevel(self.root)
        window.withdraw()
        window.title(title)
        window.configure(bg=BG)
        window.transient(self.root)
        window.bind("<Escape>", lambda event: window.destroy())
        scale = max(1.0, min(1.4, float(getattr(self.config, "font_scale", 100) or 100) / 100.0))
        width = int(round(width * scale))
        height = int(round(height * scale))
        self.root.update_idletasks()
        screen_w = max(640, self.root.winfo_screenwidth())
        screen_h = max(480, self.root.winfo_screenheight())
        width = min(width, max(540, screen_w - 60))
        height = min(height, max(440, screen_h - 80))
        raw_x = self.root.winfo_rootx() + (self.root.winfo_width() - width) // 2
        raw_y = self.root.winfo_rooty() + (self.root.winfo_height() - height) // 2
        x = max(10, min(screen_w - width - 10, raw_x))
        y = max(10, min(screen_h - height - 40, raw_y))
        window.geometry(f"{width}x{height}+{x}+{y}")
        window.minsize(min(width, 900), min(height, 520))
        window.after_idle(window.deiconify)
        return window

    def _fit_detail_window(self, window: tk.Toplevel) -> None:
        try:
            window.update_idletasks()
            screen_w = max(640, window.winfo_screenwidth())
            screen_h = max(480, window.winfo_screenheight())
            cur_w = max(window.winfo_width(), int(window.geometry().split("x")[0]))
            cur_h = max(window.winfo_height(), int(window.geometry().split("x")[1].split("+")[0]))
            req_w = window.winfo_reqwidth()
            req_h = window.winfo_reqheight()
            new_w = min(max(cur_w, req_w + 8), screen_w - 32)
            new_h = min(max(cur_h, req_h + 8), screen_h - 60)
            if new_w != cur_w or new_h != cur_h:
                x = max(10, min(screen_w - new_w - 10, window.winfo_x()))
                y = max(10, min(screen_h - new_h - 40, window.winfo_y()))
                window.geometry(f"{new_w}x{new_h}+{x}+{y}")
        except Exception:
            pass

    def _detail_header(self, window: tk.Toplevel, title: str, subtitle: str) -> None:
        header = tk.Frame(window, bg=DARK)
        header.pack(fill="x")
        light_header = _color_is_light(DARK)
        title_fg = TEXT if light_header else "#ffffff"
        sub_fg = MUTED if light_header else HEADER_SUBTLE
        box = tk.Frame(header, bg=DARK)
        box.pack(side="left", padx=18, pady=10)
        tk.Label(
            box, text=title, bg=DARK, fg=title_fg,
            font=("Segoe UI Semibold", 13), anchor="w", justify="left",
        ).pack(anchor="w")
        if subtitle:
            tk.Label(
                box, text=subtitle, bg=DARK, fg=sub_fg,
                font=("Segoe UI", 8), anchor="w", justify="left",
            ).pack(anchor="w")
        if light_header:
            tk.Frame(window, bg=BORDER, height=1).pack(fill="x")

    def _metric_row(self, parent: tk.Widget, cards: List[tuple]) -> None:
        frame = tk.Frame(parent, bg=BG)
        frame.pack(fill="x")
        for index, (value, caption) in enumerate(cards):
            card = tk.Frame(
                frame, bg=CARD, highlightbackground=BORDER, highlightthickness=1
            )
            card.grid(
                row=0, column=index, sticky="nsew",
                padx=(0 if index == 0 else 6, 0),
            )
            tk.Label(
                card, text=value, bg=CARD, fg=TEXT,
                font=("Segoe UI Semibold", 14), anchor="w",
            ).pack(anchor="w", padx=11, pady=(7, 0))
            tk.Label(
                card, text=caption, bg=CARD, fg=MUTED,
                font=("Segoe UI", 8), anchor="w",
            ).pack(anchor="w", padx=11, pady=(0, 7))
            frame.columnconfigure(index, weight=1, uniform="metrics")

    def _attempt_time(self, played_at: str) -> str:
        value = str(played_at or "")
        if len(value) >= 16:
            return f"{value[8:10]}.{value[5:7]}.{value[:4]} {value[11:16]}"
        return value or "—"

    def _replays_for_map(self, md5: str) -> List[object]:
        if not self.osu_dir:
            return []
        folder = Path(self.osu_dir) / "Replays"
        if not folder.is_dir():
            return []
        try:
            return [
                info for info in scan_replays(folder)
                if info.md5 == str(md5 or "").strip().lower()
            ]
        except OSError:
            return []

    def _import_replays_async(self) -> None:
        if self._replay_import_running or not self.osu_dir:
            return
        self._replay_import_running = True
        threading.Thread(
            target=self._import_replays_worker, daemon=True
        ).start()

    def _import_replays_worker(self) -> None:
        db = None
        try:
            folder = Path(self.osu_dir) / "Replays"
            infos = scan_replays(folder) if folder.is_dir() else []
            db = PlayDB(self.db_path)
            full_refresh = (
                db.get_meta("replay_meta_version", "")
                != REPLAY_META_VERSION
            )
            existing = set()
            if not full_refresh:
                for row in db.conn.execute(
                    "SELECT md5, ticks FROM plays WHERE source LIKE 'replay%'"
                ):
                    existing.add(
                        (str(row[0]).strip().lower(), int(row[1] or 0))
                    )
            object_cache: Dict[str, int] = {}
            songs_dir = Path(self.osu_dir) / "Songs"
            records = []
            for info in infos:
                key = (info.md5, int(info.ticks or 0))
                if not full_refresh and key in existing:
                    continue
                moment = ticks_to_datetime(info.ticks)
                if moment is None:
                    continue
                duration = int(info.duration_ms or 0)
                if duration <= 0:
                    duration = read_replay_duration(info.path)
                total_time = 0
                object_count = 0
                row = db.conn.execute(
                    "SELECT folder, osu_file, total_time_ms "
                    "FROM beatmaps WHERE md5=?",
                    (info.md5,),
                ).fetchone()
                if row is not None:
                    folder_name = str(row["folder"] or "").strip()
                    osu_file = str(row["osu_file"] or "").strip()
                    total_time = int(row["total_time_ms"] or 0)
                    if folder_name and osu_file:
                        map_path = songs_dir / folder_name / osu_file
                        cache_key = str(map_path)
                        if cache_key not in object_cache:
                            object_cache[cache_key] = (
                                read_object_count(map_path)
                                if map_path.is_file() else 0
                            )
                        object_count = object_cache[cache_key]
                judged = int(info.judged_objects or 0)
                completed = bool(info.completed)
                reason = str(info.end_reason or "completed")
                if not completed:
                    reason = (
                        "fail" if info.last_life <= 0.001 else "exit"
                    )
                elif object_count:
                    if judged < object_count:
                        completed = False
                        reason = (
                            "fail" if info.last_life <= 0.001 else "exit"
                        )
                    else:
                        completed = True
                        reason = "completed"
                elif (
                    total_time
                    and duration
                    and duration < total_time * 0.85
                ):
                    completed = False
                    reason = (
                        "fail" if info.last_life <= 0.001 else "exit"
                    )
                records.append({
                    "md5": info.md5,
                    "ticks": info.ticks,
                    "played_at": moment.strftime("%Y-%m-%d %H:%M:%S"),
                    "day": moment.strftime("%Y-%m-%d"),
                    "score": info.score,
                    "mods": info.mods,
                    "mode": info.mode,
                    "c300": info.c300,
                    "c100": info.c100,
                    "c50": info.c50,
                    "geki": info.geki,
                    "katu": info.katu,
                    "miss": info.miss,
                    "combo": info.combo,
                    "player": info.player or self.player_filter,
                    "artist": info.artist,
                    "title": info.title,
                    "diff": info.diff,
                    "beatmap_id": info.beatmap_id,
                    "duration_ms": duration,
                    "completed": 1 if completed else 0,
                    "end_reason": reason,
                })
            count = db.import_replays(records)
            if full_refresh:
                db.set_meta("replay_meta_version", REPLAY_META_VERSION)
            self._replays_imported = True
            self.out_queue.put(("replays_imported", {"count": count}))
        except Exception as exc:
            self.out_queue.put(("replays_import_error", str(exc)))
        finally:
            self._replay_import_running = False
            if db is not None:
                db.close()

    def _find_replay(self, play: Dict[str, object]) -> Optional[object]:
        md5 = str(play.get("md5") or "")
        if not md5:
            return None
        score = int(play.get("score") or 0)
        player = str(play.get("player") or "")
        ticks = int(play.get("ticks") or 0)
        directories: List[Path] = []
        data_replays_dir = None
        if self.osu_dir:
            directories.append(Path(self.osu_dir) / "Replays")
            data_replays_dir = Path(self.osu_dir) / "Data" / "r"
            directories.append(data_replays_dir)
        home = Path.home()
        directories.extend([
            home / "Downloads",
            home / "Desktop",
            home / "Documents",
        ])
        found = []
        for directory in directories:
            if not directory.is_dir():
                continue
            name_prefix = (
                md5
                if data_replays_dir is not None
                and directory == data_replays_dir
                else ""
            )
            info = find_local_replay(
                directory, md5, score, player, ticks,
                name_prefix=name_prefix,
            )
            if info is not None:
                found.append(info)
        if not found:
            return None

        replays_dir = (
            Path(self.osu_dir) / "Replays" if self.osu_dir else None
        )
        data_replays_dir = (
            Path(self.osu_dir) / "Data" / "r" if self.osu_dir else None
        )

        def rank(info):
            same_score = 0 if score and int(info.score) == score else 1
            tick_delta = abs(int(info.ticks) - ticks) if ticks else 10 ** 18
            location = 2
            try:
                parent = info.path.parent.resolve()
                if replays_dir is not None and parent == replays_dir.resolve():
                    location = 0
                elif (
                    data_replays_dir is not None
                    and parent == data_replays_dir.resolve()
                ):
                    location = 1
            except OSError:
                location = 2
            return (same_score, tick_delta, location)

        return min(found, key=rank)

    def _find_embedded_replay(
        self, play: Dict[str, object]
    ) -> Optional[Dict[str, object]]:
        if not self.osu_dir:
            return None
        scores = Path(self.osu_dir) / "scores.db"
        if not scores.is_file():
            return None
        md5 = str(play.get("md5") or "")
        score = int(play.get("score") or 0)
        ticks = int(play.get("ticks") or 0)
        player = str(play.get("player") or "")
        try:
            key = (
                scores.stat().st_mtime_ns,
                md5,
                score,
                ticks,
                player.casefold(),
            )
        except OSError:
            return None
        if key in self._embedded_replay_cache:
            return self._embedded_replay_cache[key]
        info = find_embedded_replay(scores, md5, score, ticks, player)
        if len(self._embedded_replay_cache) >= 8:
            self._embedded_replay_cache.clear()
        self._embedded_replay_cache[key] = info
        return info

    def _open_embedded_replay(
        self, play: Dict[str, object], notify: bool = True
    ) -> bool:
        info = self._find_embedded_replay(play)
        if not info:
            return False
        cache_dir = Path(tempfile.gettempdir()) / "osu_play_log_replays"
        try:
            cache_dir.mkdir(parents=True, exist_ok=True)
            cutoff = time.time() - 7 * 24 * 3600
            for old in cache_dir.glob("*.osr"):
                try:
                    if old.stat().st_mtime < cutoff:
                        old.unlink()
                except OSError:
                    pass
            name = (
                f"{str(info.get('md5') or '')[:12]}_"
                f"{int(info.get('score') or 0)}_"
                f"{int(info.get('ticks') or 0)}.osr"
            )
            path = cache_dir / name
            if not path.is_file() or path.stat().st_size == 0:
                if not write_embedded_replay(info, path):
                    return False
        except OSError:
            return False
        if notify:
            self._set_status("Открываю реплей из scores.db…")
        osu_exe = Path(self.osu_dir) / "osu!.exe" if self.osu_dir else None
        return open_replay(path, osu_exe)

    def _open_replay_for_play(self, play: Dict[str, object]) -> None:
        if self._replay_lookup_running:
            return
        self._replay_lookup_running = True
        self._set_status("Ищу реплей…")
        threading.Thread(
            target=self._replay_lookup_worker,
            args=(dict(play),),
            daemon=True,
        ).start()

    def _replay_lookup_worker(self, play: Dict[str, object]) -> None:
        try:
            info = self._find_replay(play)
            if info is not None:
                osu_exe = (
                    Path(self.osu_dir) / "osu!.exe" if self.osu_dir else None
                )
                if open_replay(info.path, osu_exe):
                    self.out_queue.put((
                        "replay_status",
                        f"Открываю реплей: {info.path.name}",
                    ))
                else:
                    self.out_queue.put((
                        "replay_error",
                        f"Не удалось открыть файл:\n{info.path}",
                    ))
                return

            if self._open_embedded_replay(play, notify=False):
                self.out_queue.put((
                    "replay_status", "Открыт реплей из scores.db"
                ))
                return

            online_id = int(play.get("online_score_id") or 0)
            if online_id:
                webbrowser.open(
                    replay_download_url(
                        online_id, int(play.get("mode") or 0)
                    )
                )
                self.out_queue.put((
                    "replay_status",
                    "Локального .osr нет — открываю скачивание реплея с osu!",
                ))
                return

            self.out_queue.put(("replay_missing", None))
        except Exception as exc:
            self.out_queue.put((
                "replay_error", f"Не удалось открыть реплей:\n{exc}"
            ))
        finally:
            self._replay_lookup_running = False

    def _mods_legend(self, plays: List[Dict[str, object]]) -> str:
        acronyms: List[str] = []
        for play in plays:
            for name in mods_to_pretty(int(play.get("mods") or 0)).split(" + "):
                if name not in acronyms:
                    acronyms.append(name)
        parts = []
        for name in acronyms:
            if name == "NM":
                parts.append("NM — No Mod")
            else:
                parts.append(f"{name} — {MOD_LONG_NAMES.get(name, name)}")
        return "Моды: " + (" · ".join(parts) if parts else "нет данных")

    def _group_attempts(self, plays: List[Dict[str, object]]) -> List[tuple]:
        """Группирует попытки: завершённая — родитель, фейлы перед ней — дети."""
        chronological = sorted(plays, key=lambda play: str(play.get("played_at") or ""))
        groups = []
        failed: List[Dict[str, object]] = []
        for play in chronological:
            if int(play.get("completed") or 0):
                groups.append((play, failed))
                failed = []
            else:
                failed.append(play)
        if failed:
            groups.append((None, failed))
        groups.reverse()
        return groups

    def _show_map_summary(
        self, md5: str, mods: int = 0, highlight_day: str = ""
    ) -> None:
        summary = self.db.map_summary(md5)
        if not summary:
            row = self.db.conn.execute(
                "SELECT * FROM beatmaps WHERE md5=?", (md5,)
            ).fetchone()
            if not row:
                return
            summary = dict(row)
        plays = [dict(row) for row in self.db.map_plays(md5)]
        title = self._map_label(
            summary.get("artist"),
            summary.get("title"),
            md5,
            summary.get("beatmap_id"),
        )
        stars = summary.get("stars")
        if mods:
            modded = self._modded_stars(
                md5, summary.get("folder"), summary.get("osu_file"),
                int(mods),
            )
            if modded is not None:
                stars = modded
        od = summary.get("od")
        status_map = {
            0: "статус неизвестен", 1: "unsubmitted", 2: "unranked",
            4: "ranked", 5: "approved", 6: "qualified", 7: "loved",
        }
        status = status_map.get(int(summary.get("ranked_status") or 0), "—")
        subtitle = f"[{clean_text(summary.get('diff'))}]"
        if stars:
            subtitle += f" · ★{float(stars):.2f}"
        if mods:
            subtitle += f" · {mods_to_str(int(mods))}"
        if od is not None:
            subtitle += f" · OD {float(od):.1f}"
        total_length = int(summary.get("total_time_ms") or 0)
        if total_length:
            subtitle += f" · длина {format_duration_ms(total_length)}"
        subtitle += f" · {status}"

        window = self._detail_window("Сводка по карте", 1080, 700)
        self._detail_header(window, title, subtitle)

        body = tk.Frame(window, bg=BG)
        body.pack(fill="both", expand=True, padx=12, pady=(10, 8))

        def number(value, digits=1, suffix=""):
            if value is None:
                return "—"
            return f"{float(value):.{digits}f}{suffix}"

        self._metric_row(body, [
            (fmt_int(int(summary.get("attempts") or 0)), "попыток"),
            (fmt_int(int(summary.get("days") or 0)), "дней"),
            (number(summary.get("accuracy"), 2, "%"), "аккураси"),
            ("≈ " + number(summary.get("accuracy_od8"), 2, "%"),
             f"аккураси при OD {self.target_od:g}"),
            (number(summary.get("hit_rate"), 2, "%"), "попаданий"),
            (number(summary.get("ur"), 0), "средний UR"),
            (self._pp_label(
                summary.get("best_pp"), summary.get("ranked_status")
             ), "лучший PP за попытку"),
        ])

        meta_bits = []
        if summary.get("first_played"):
            meta_bits.append(f"первый раз {format_day_short(str(summary['first_played']))}")
        if summary.get("last_played"):
            meta_bits.append(f"последний {format_day_short(str(summary['last_played']))}")
        failed = int(summary.get("failed") or 0)
        if failed:
            meta_bits.append(f"незавершённых {failed}")
        tk.Label(
            body, text=" · ".join(meta_bits), bg=BG, fg=MUTED,
            font=("Segoe UI", 8), anchor="w",
        ).pack(fill="x", pady=(6, 5))
        tempo_text = self._tempo_summary_text(summary)
        if tempo_text:
            tk.Label(
                body, text="Темп: " + tempo_text, bg=BG, fg=MUTED,
                font=("Segoe UI", 8), anchor="w",
            ).pack(fill="x", pady=(0, 5))
        pending_pp = self.db.pending_pp_for_map(md5)
        if pending_pp and PP_AVAILABLE:
            pp_row = tk.Frame(body, bg=BG)
            pp_row.pack(fill="x", pady=(0, 5))
            ttk.Button(
                pp_row,
                text=f"Посчитать PP ({len(pending_pp)})",
                command=lambda: self._calc_map_pp(md5, window),
            ).pack(side="left")
            tk.Label(
                pp_row, text="PP для этих попыток ещё не посчитан",
                bg=BG, fg=MUTED, font=("Segoe UI", 8),
            ).pack(side="left", padx=(8, 0))
        self._map_pp_windows[md5] = window
        window.bind(
            "<Destroy>",
            lambda event, key=md5: self._map_pp_windows.pop(key, None),
            add="+",
        )

        tree_card = tk.Frame(body, bg=CARD, highlightbackground=BORDER, highlightthickness=1)
        tree_card.pack(fill="both", expand=True)
        tree_card.rowconfigure(0, weight=1)
        tree_card.columnconfigure(0, weight=1)

        tree = ttk.Treeview(
            tree_card,
            columns=("player", "mods", "skin", "score", "miss", "acc", "od8", "ur", "pp", "progress", "state"),
            show="tree headings",
            selectmode="browse",
        )
        tree.heading("#0", text="Попытка")
        headings = {
            "player": "Игрок", "mods": "Моды", "skin": "Скин", "score": "Счёт",
            "miss": "Миссы",
            "acc": "Акк.", "od8": f"≈OD{self.target_od:g}", "ur": "UR", "pp": "PP",
            "progress": "Пройдено", "state": "Статус",
        }
        for column, text in headings.items():
            tree.heading(column, text=text)
        tree.column("#0", width=180, minwidth=145, stretch=False, anchor="w")
        tree.column("player", width=85, minwidth=65, stretch=False, anchor="w")
        tree.column("mods", width=90, minwidth=64, stretch=False, anchor="center")
        tree.column("skin", width=130, minwidth=90, stretch=True, anchor="w")
        tree.column("score", width=72, minwidth=64, stretch=False, anchor="e")
        tree.column("miss", width=52, minwidth=44, stretch=False, anchor="center")
        tree.column("acc", width=52, minwidth=46, stretch=False, anchor="center")
        tree.column("od8", width=56, minwidth=48, stretch=False, anchor="center")
        tree.column("ur", width=46, minwidth=40, stretch=False, anchor="center")
        tree.column("pp", width=48, minwidth=42, stretch=False, anchor="center")
        tree.column("progress", width=92, minwidth=82, stretch=False, anchor="center")
        tree.column("state", width=80, minwidth=70, stretch=False, anchor="center")
        tree.grid(row=0, column=0, sticky="nsew")
        scroll = ttk.Scrollbar(tree_card, orient="vertical", command=tree.yview)
        scroll.grid(row=0, column=1, sticky="ns")
        tree_hscroll = ttk.Scrollbar(
            tree_card, orient="horizontal", command=tree.xview
        )
        tree_hscroll.grid(row=1, column=0, sticky="ew")
        _attach_autohide_scrollbar(tree, scroll, "vertical")
        _attach_autohide_scrollbar(tree, tree_hscroll, "horizontal")
        tree.tag_configure("failed", background=ROW_FAILED)
        tree.tag_configure("group", background=ROW_GROUP)
        tree.tag_configure("day_match", background=ROW_TODAY)

        plays_by_iid: Dict[str, Dict[str, object]] = {}
        groups = self._group_attempts(plays)

        def progress_text(play: Dict[str, object]) -> str:
            if int(play.get("completed") or 0):
                return "—"
            duration = int(play.get("duration_ms") or 0)
            if duration and total_length:
                return f"{format_duration_ms(duration)} / {format_duration_ms(total_length)}"
            if duration:
                return format_duration_ms(duration)
            if total_length:
                return f"— / {format_duration_ms(total_length)}"
            return "—"

        def state_label(play: Dict[str, object]) -> str:
            if int(play.get("completed") or 0):
                return "завершена"
            reason = str(play.get("end_reason") or "")
            if reason == "fail":
                return "фейл"
            if reason == "exit":
                return "выход"
            return "фейл/выход"

        def attempt_values(play: Dict[str, object]):
            accuracy = play.get("accuracy")
            od8 = play.get("accuracy_od8")
            ur = play.get("ur")
            pp = play.get("pp")
            return (
                display_player_name(play.get("player")) or "—",
                mods_to_str(int(play.get("mods") or 0)) or "NM",
                clean_text(play.get("skin")) or "—",
                fmt_int(int(play.get("score") or 0)),
                fmt_int(int(play.get("miss") or 0)),
                f"{float(accuracy):.1f}%" if accuracy is not None else "—",
                f"{float(od8):.1f}%" if od8 is not None else "—",
                f"{float(ur):.0f}" if ur is not None else "—",
                f"{float(pp):.0f}" if pp is not None else "—",
                progress_text(play),
                state_label(play),
            )

        sort_state = {"key": "date", "desc": True}

        def group_play(group):
            parent, failed_plays = group
            if parent is not None:
                return parent
            return failed_plays[0] if failed_plays else {}

        def group_value(group):
            play = group_play(group)
            key = sort_state["key"]
            if key == "date":
                return str(play.get("played_at") or "")
            if key == "player":
                return display_player_name(play.get("player")).casefold()
            if key == "mods":
                return int(play.get("mods") or 0)
            if key == "skin":
                return clean_text(play.get("skin")).casefold()
            if key == "score":
                return int(play.get("score") or 0)
            if key == "miss":
                return int(play.get("miss") or 0)
            if key == "acc":
                return float(play.get("accuracy") or -1)
            if key == "od8":
                return float(play.get("accuracy_od8") or -1)
            if key == "ur":
                return float(play.get("ur") or -1)
            if key == "pp":
                return float(play.get("pp") or -1)
            if key == "progress":
                return int(play.get("duration_ms") or 0)
            return int(play.get("completed") or 0)

        def update_headings():
            labels = {
                "#0": "Попытка",
                "player": "Игрок", "mods": "Моды", "skin": "Скин", "score": "Счёт",
                "miss": "Миссы",
                "acc": "Акк.", "od8": f"≈OD{self.target_od:g}", "ur": "UR",
                "pp": "PP", "progress": "Пройдено", "state": "Статус",
            }
            command_keys = {
                "#0": "date", "player": "player", "mods": "mods", "skin": "skin",
                "score": "score", "miss": "miss", "acc": "acc", "od8": "od8",
                "ur": "ur", "pp": "pp", "progress": "progress",
                "state": "state",
            }
            display: Dict[str, str] = {}
            for column, text in labels.items():
                key = command_keys[column]
                if key == sort_state["key"]:
                    text += "  ▼ " if sort_state["desc"] else "  ▲ "
                display[column] = text
                tree.heading(
                    column, text=text,
                    command=lambda k=key: sort_by(k),
                )
            self._fit_heading_widths(tree, display)

        def sort_by(key: str):
            if sort_state["key"] == key:
                sort_state["desc"] = not sort_state["desc"]
            else:
                sort_state["key"] = key
                sort_state["desc"] = key not in ("mods", "skin", "player")
            populate()

        def matches_day(play: Dict[str, object]) -> bool:
            if not highlight_day:
                return False
            day_val = str(play.get("day") or "")
            if day_val == highlight_day:
                return True
            return str(play.get("played_at") or "").startswith(highlight_day)

        def populate():
            tree.delete(*tree.get_children())
            plays_by_iid.clear()
            first_day_iid = ""
            ordered_groups = sorted(
                groups, key=group_value, reverse=sort_state["desc"]
            )
            counter = 0
            for parent_play, failed_plays in ordered_groups:
                if parent_play is not None:
                    counter += 1
                    parent_iid = f"attempt:{counter}"
                    plays_by_iid[parent_iid] = parent_play
                    is_day = matches_day(parent_play)
                    if is_day and not first_day_iid:
                        first_day_iid = parent_iid
                    p_tags = ("day_match",) if is_day else ("group",)
                    tree.insert(
                        "", "end", iid=parent_iid, open=True,
                        text=f"✓ {self._attempt_time(str(parent_play.get('played_at') or ''))}",
                        values=attempt_values(parent_play),
                        tags=p_tags,
                    )
                    parent_for_children = parent_iid
                else:
                    counter += 1
                    parent_iid = f"group:{counter}"
                    tree.insert(
                        "", "end", iid=parent_iid, open=True,
                        text=f"✕ Незавершённые попытки ({len(failed_plays)})",
                        values=("", "", "", "", "", "", "", "", "", "", "—"),
                        tags=("group",),
                    )
                    parent_for_children = parent_iid
                for play in sorted(
                    failed_plays,
                    key=lambda item: str(item.get("played_at") or ""),
                    reverse=True,
                ):
                    counter += 1
                    iid = f"attempt:{counter}"
                    plays_by_iid[iid] = play
                    is_day = matches_day(play)
                    if is_day and not first_day_iid:
                        first_day_iid = iid
                    c_tags = ("day_match",) if is_day else ("failed",)
                    tree.insert(
                        parent_for_children, "end", iid=iid, open=False,
                        text=f"✕ {self._attempt_time(str(play.get('played_at') or ''))}",
                        values=attempt_values(play),
                        tags=c_tags,
                    )
            update_headings()
            restore_score_selection(first_day_iid)

        def remember_score_selection(_event=None) -> None:
            selection = tree.selection()
            if not selection:
                return
            play = plays_by_iid.get(selection[0])
            if play is None:
                self._map_score_selection.pop(str(md5), None)
                return
            score_id = play.get("id")
            if score_id is not None:
                self._map_score_selection[str(md5)] = str(score_id)

        def restore_score_selection(fallback_iid: str = "") -> None:
            key = str(self._map_score_selection.get(str(md5)) or "")
            if key and not highlight_day:
                for iid, play in plays_by_iid.items():
                    if str(play.get("id") or "") != key:
                        continue
                    parent = tree.parent(iid)
                    while parent:
                        tree.item(parent, open=True)
                        parent = tree.parent(parent)
                    tree.selection_set(iid)
                    tree.focus(iid)
                    tree.see(iid)
                    return
            if fallback_iid and tree.exists(fallback_iid):
                parent = tree.parent(fallback_iid)
                while parent:
                    tree.item(parent, open=True)
                    parent = tree.parent(parent)
                tree.selection_set(fallback_iid)
                tree.focus(fallback_iid)
                tree.see(fallback_iid)

        tree.bind("<<TreeviewSelect>>", remember_score_selection)
        populate()

        tree.bind(
            "<Double-1>",
            lambda event: self._attempt_stats_from_tree(tree, plays_by_iid, summary),
        )

        footer = tk.Frame(body, bg=BG)
        footer.pack(fill="x", pady=(7, 0))
        tk.Label(
            footer, text=self._mods_legend(plays), bg=BG, fg=MUTED,
            font=("Segoe UI", 8), anchor="w",
        ).pack(anchor="w")
        tk.Label(
            footer,
            text="Скин и UR записываются live-трекером; у старых скоров этих данных нет. "
                 "Двойной клик по попытке — подробная статистика.",
            bg=BG, fg=MUTED, font=("Segoe UI", 8), anchor="w", justify="left",
        ).pack(anchor="w", pady=(2, 6))

        buttons = tk.Frame(footer, bg=BG)
        buttons.pack(fill="x")
        ttk.Button(
            buttons, text="Открыть день выбранной попытки",
            command=lambda: self._open_day_from_tree(window, tree, plays_by_iid),
        ).pack(side="left")
        def open_selected_replay() -> None:
            selection = tree.selection()
            play = plays_by_iid.get(selection[0]) if selection else None
            if play is not None:
                self._open_replay_for_play(play)
        ttk.Button(
            buttons, text="Реплей выбранной попытки",
            command=open_selected_replay,
        ).pack(side="left", padx=(6, 0))
        def open_selected_pp() -> None:
            selection = tree.selection()
            play = plays_by_iid.get(selection[0]) if selection else None
            mods_val = int(play.get("mods") or 0) if play is not None else 0
            self._show_pp_calculator(
                summary, initial_mods=mods_val, initial_play=play
            )
        ttk.Button(
            buttons, text="Возможный PP",
            command=open_selected_pp,
        ).pack(side="left", padx=(6, 0))
        def open_selected_bpm() -> None:
            selection = tree.selection()
            play = plays_by_iid.get(selection[0]) if selection else None
            mods_val = int(play.get("mods") or 0) if play is not None else 0
            self._show_bpm_analyzer(summary, initial_mods=mods_val)
        ttk.Button(
            buttons, text="BPM / темп",
            command=open_selected_bpm,
        ).pack(side="left", padx=(6, 0))
        ttk.Button(buttons, text="Закрыть", command=window.destroy).pack(side="right")
        self._fit_detail_window(window)

    def _attempt_stats_from_tree(
        self,
        tree: ttk.Treeview,
        plays_by_iid: Dict[str, Dict[str, object]],
        summary: Dict[str, object],
    ) -> None:
        selection = tree.selection()
        if not selection:
            return
        play = plays_by_iid.get(selection[0])
        if play is not None:
            self._show_attempt_stats(play, summary)

    def _open_day_from_tree(
        self,
        window: tk.Toplevel,
        tree: ttk.Treeview,
        plays_by_iid: Dict[str, Dict[str, object]],
    ) -> None:
        selection = tree.selection()
        play = plays_by_iid.get(selection[0]) if selection else None
        if play is None:
            return
        day = str(play.get("day") or "")
        if not day:
            return
        window.destroy()
        self.notebook.select(self.tab_days)
        if self.days_tree.exists(day):
            self.days_tree.selection_set(day)
            self.days_tree.see(day)
            self.selected_day = day
            self._load_day_details(day)

    def _background_from_osu(self, osu_path: Path) -> str:
        try:
            with osu_path.open("r", encoding="utf-8-sig", errors="ignore") as fh:
                in_events = False
                for line in fh:
                    stripped = line.strip()
                    if not stripped:
                        continue
                    if stripped.startswith("["):
                        in_events = stripped.lower().startswith("[events]")
                        continue
                    if not in_events:
                        continue
                    parts = line.split(",", 2)
                    if len(parts) < 3:
                        continue
                    if parts[0].strip() != "0" or parts[1].strip() != "0":
                        continue
                    raw = parts[2].strip()
                    if not raw.startswith('"'):
                        continue
                    name = raw[1:].split('"', 1)[0].strip()
                    if Path(name).suffix.lower() in (
                        ".jpg", ".jpeg", ".png", ".bmp", ".gif", ".webp",
                    ):
                        return name
        except OSError:
            return ""
        return ""

    def _fallback_background(self, song_dir: Path) -> Optional[Path]:
        images: List[Path] = []
        try:
            for path in song_dir.rglob("*"):
                if not path.is_file():
                    continue
                if path.suffix.lower() in (
                    ".jpg", ".jpeg", ".png", ".bmp", ".gif", ".webp",
                ):
                    images.append(path)
        except OSError:
            return None
        if not images:
            return None

        def rank(path: Path):
            stem = path.stem.casefold()
            if stem in ("bg", "background", "back"):
                return (0, len(stem))
            if stem.startswith(("bg", "background")):
                return (1, len(stem))
            return (2, len(stem))

        images.sort(key=rank)
        return images[0]

    def _beatmap_background_path(
        self, summary: Dict[str, object]
    ) -> Optional[Path]:
        if not self.osu_dir:
            return None
        md5 = str(summary.get("md5") or "")
        if not md5:
            return None
        try:
            row = self.db.conn.execute(
                "SELECT folder, osu_file FROM beatmaps WHERE md5=?",
                (md5,),
            ).fetchone()
        except sqlite3.Error:
            return None
        if row is None:
            return None
        folder = str(row["folder"] or "").strip("\r\n")
        osu_file = str(row["osu_file"] or "").strip("\r\n")
        if not folder:
            return None
        song_dir = Path(self.osu_dir) / "Songs" / folder
        if not song_dir.is_dir():
            return None
        background = ""
        if osu_file:
            osu_path = song_dir / osu_file
            if osu_path.is_file():
                background = self._background_from_osu(osu_path)
        if background:
            candidate = song_dir / background
            if candidate.is_file():
                return candidate
            target = background.replace("\\", "/").split("/")[-1].casefold()
            try:
                for path in song_dir.rglob("*"):
                    if path.is_file() and path.name.casefold() == target:
                        return path
            except OSError:
                pass
        return self._fallback_background(song_dir)

    def _beatmap_background_image(
        self, summary: Dict[str, object]
    ) -> Optional[object]:
        md5 = str(summary.get("md5") or "")
        if md5 in self._beatmap_bg_cache:
            return self._beatmap_bg_cache[md5]
        image = None
        path = self._beatmap_background_path(summary)
        if path is not None:
            try:
                from PIL import Image
                with Image.open(path) as opened:
                    image = opened.convert("RGB")
            except Exception:
                image = None
        if len(self._beatmap_bg_cache) >= 12:
            self._beatmap_bg_cache.clear()
        self._beatmap_bg_cache[md5] = image
        return image

    def _calc_map_pp(self, md5: str, window=None) -> None:
        if md5 in self._pp_map_running or not self.osu_dir:
            return
        if not PP_AVAILABLE:
            return
        songs = Path(self.osu_dir) / "Songs"
        if not songs.is_dir():
            return
        rows = [dict(row) for row in self.db.pending_pp_for_map(md5)]
        if not rows:
            return
        self._pp_map_running.add(md5)
        self._set_status(
            f"Считаю PP для карты ({len(rows)})…"
        )

        def work() -> None:
            db = None
            try:
                db = PlayDB(self.db_path)
                calculator = PPCalculator(songs)
                done = 0
                for row in rows:
                    db.set_pp(int(row["id"]), calculator.pp_for_row(row))
                    done += 1
                self.out_queue.put(
                    ("pp_map_done", {"md5": md5, "count": done})
                )
            except Exception as exc:
                self.out_queue.put(
                    ("pp_map_error", {"md5": md5, "error": str(exc)})
                )
            finally:
                if db is not None:
                    db.close()

        threading.Thread(target=work, daemon=True).start()

    def _beatmap_osu_path(
        self, summary: Dict[str, object]
    ) -> Optional[Path]:
        if not self.osu_dir:
            return None
        md5 = str(summary.get("md5") or "")
        if not md5:
            return None
        try:
            row = self.db.conn.execute(
                "SELECT folder, osu_file FROM beatmaps WHERE md5=?",
                (md5,),
            ).fetchone()
        except sqlite3.Error:
            return None
        if row is None:
            return None
        folder = str(row["folder"] or "").strip("\r\n")
        osu_file = str(row["osu_file"] or "").strip("\r\n")
        if not folder:
            return None
        song_dir = Path(self.osu_dir) / "Songs" / folder
        if not song_dir.is_dir():
            return None
        if osu_file:
            path = song_dir / osu_file
            if path.is_file():
                return path
        try:
            return next(iter(sorted(song_dir.glob("*.osu"))), None)
        except OSError:
            return None

    def _beatmap_tempo(
        self, summary: Dict[str, object]
    ) -> Optional[Dict[str, object]]:
        md5 = str(summary.get("md5") or "")
        if md5 in self._tempo_cache:
            return self._tempo_cache[md5]
        path = self._beatmap_osu_path(summary)
        info = analyze_beatmap_tempo(path) if path is not None else None
        if len(self._tempo_cache) >= 12:
            self._tempo_cache.clear()
        self._tempo_cache[md5] = info
        return info

    def _tempo_summary_text(self, summary: Dict[str, object]) -> str:
        info = self._beatmap_tempo(summary)
        if not info:
            return ""
        low = float(info.get("bpm_min") or 0)
        high = float(info.get("bpm_max") or 0)
        main = float(info.get("bpm_main") or 0)
        if high - low >= 1 and low > 0 and high / low <= 3:
            bpm_text = f"BPM {low:.0f}–{high:.0f} (осн. {main:.0f})"
        else:
            bpm_text = f"BPM {main:.0f}"
        parts = [bpm_text]
        label = str(info.get("divisor_label") or "")
        if label:
            parts.append(f"деление {label}")
        peak_nps = int(info.get("peak_nps") or 0)
        if peak_nps:
            parts.append(f"прохождение ≈ {peak_nps} нот/с")
        return " · ".join(parts)

    def _tempo_short_text(self, summary: Dict[str, object]) -> str:
        info = self._beatmap_tempo(summary)
        if not info:
            return "—"
        text = f"{float(info.get('bpm_main') or 0):.0f}"
        label = str(info.get("divisor_label") or "")
        if label:
            text += f" · {label}"
        return text

    def _show_bpm_analyzer(
        self, summary: Dict[str, object], initial_mods: int = 0
    ) -> None:
        t0 = time.perf_counter()
        md5 = str(summary.get("md5") or "")
        self._tempo_cache.pop(md5, None)
        info = self._beatmap_tempo(summary)
        if not info:
            messagebox.showinfo(
                "BPM",
                "Не найден .osu файл карты или в ней нет данных темпа",
                parent=self.root,
            )
            return

        window = self._detail_window("Темп и BPM карты", 790, 690)
        try:
            window.minsize(700, 600)
        except tk.TclError:
            pass
        title = self._map_label(
            summary.get("artist"),
            summary.get("title"),
            md5,
            summary.get("beatmap_id"),
        )
        diff = clean_text(summary.get("diff"))
        self._detail_header(window, title, f"[{diff}]")

        body = tk.Frame(window, bg=BG)
        body.pack(fill="both", expand=True, padx=14, pady=(10, 8))

        init_mods = int(initial_mods or 0)
        if init_mods & (64 | (1 << 9)):
            init_rate = 1.5
        elif init_mods & 256:
            init_rate = 0.75
        else:
            init_rate = 1.0
        rate_state = {"rate": init_rate}

        top_bar = tk.Frame(
            body, bg=CARD, highlightbackground=BORDER, highlightthickness=1
        )
        top_bar.pack(fill="x")
        top_inner = tk.Frame(top_bar, bg=CARD)
        top_inner.pack(fill="x", padx=12, pady=8)
        tk.Label(
            top_inner, text="Режим скорости:", bg=CARD, fg=TEXT,
            font=("Segoe UI Semibold", 9),
        ).pack(side="left")

        rate_buttons: Dict[float, tk.Button] = {}
        rate_specs = (
            (1.0, "Обычная (NM · 1.0x)"),
            (1.5, "Double Time (DT/NC · 1.5x)"),
            (0.75, "Half Time (HT · 0.75x)"),
        )
        light_btn = _color_is_light(PINK)
        primary_fg = TEXT if light_btn else "#ffffff"

        main_bpm_var = tk.StringVar(value="—")
        bpm_range_var = tk.StringVar(value="")
        peak_nps_var = tk.StringVar(value="—")
        peak_sub_var = tk.StringVar(value="")
        stream_var = tk.StringVar(value="—")
        stream_sub_var = tk.StringVar(value="")
        avg_nps_var = tk.StringVar(value="—")
        avg_sub_var = tk.StringVar(value="")

        cards_row = tk.Frame(body, bg=BG)
        cards_row.pack(fill="x", pady=(8, 0))
        for col in range(4):
            cards_row.columnconfigure(col, weight=1, uniform="bpmcards")

        card_defs = (
            ("Основной BPM", main_bpm_var, bpm_range_var),
            ("Пик кликов/с", peak_nps_var, peak_sub_var),
            ("Ритм / деление", stream_var, stream_sub_var),
            ("Средняя плотность", avg_nps_var, avg_sub_var),
        )
        for col, (caption, val_var, sub_var) in enumerate(card_defs):
            c = tk.Frame(
                cards_row, bg=CARD, highlightbackground=BORDER, highlightthickness=1
            )
            c.grid(
                row=0, column=col, sticky="nsew",
                padx=(0 if col == 0 else 4, 0 if col == 3 else 4),
            )
            tk.Label(
                c, text=caption, bg=CARD, fg=MUTED,
                font=("Segoe UI", 8), anchor="w",
            ).pack(fill="x", padx=10, pady=(7, 0))
            tk.Label(
                c, textvariable=val_var, bg=CARD, fg=PINK,
                font=("Segoe UI Semibold", 15), anchor="w",
            ).pack(fill="x", padx=10, pady=(1, 0))
            tk.Label(
                c, textvariable=sub_var, bg=CARD, fg=MUTED,
                font=("Segoe UI", 7), anchor="w",
            ).pack(fill="x", padx=10, pady=(0, 7))

        chart_card = tk.Frame(
            body, bg=CARD, highlightbackground=BORDER, highlightthickness=1
        )
        chart_card.pack(fill="x", pady=(8, 0))
        chart_head = tk.Frame(chart_card, bg=CARD)
        chart_head.pack(fill="x", padx=12, pady=(8, 2))
        tk.Label(
            chart_head, text="График BPM и кликов в секунду по времени карты",
            bg=CARD, fg=TEXT, font=("Segoe UI Semibold", 9),
        ).pack(side="left")
        legend_frame = tk.Frame(chart_head, bg=CARD)
        legend_frame.pack(side="right")
        tk.Label(
            legend_frame, text="● Клики/с", bg=CARD, fg=PINK,
            font=("Segoe UI", 8),
        ).pack(side="left", padx=(0, 10))
        tk.Label(
            legend_frame, text="● BPM", bg=CARD, fg=BLUE,
            font=("Segoe UI", 8),
        ).pack(side="left")

        canvas = tk.Canvas(
            chart_card, bg=CARD, highlightthickness=0, height=205
        )
        canvas.pack(fill="x", padx=10, pady=(2, 8))
        hover_state: Dict[str, object] = {"points": []}

        seg_card = tk.Frame(
            body, bg=CARD, highlightbackground=BORDER, highlightthickness=1
        )
        seg_card.pack(fill="both", expand=True, pady=(8, 0))
        seg_card.rowconfigure(1, weight=1)
        seg_card.columnconfigure(0, weight=1)
        tk.Label(
            seg_card, text="Изменения BPM на карте", bg=CARD, fg=TEXT,
            font=("Segoe UI Semibold", 9), anchor="w",
        ).grid(row=0, column=0, columnspan=2, sticky="w", padx=12, pady=(8, 4))

        seg_tree = ttk.Treeview(
            seg_card,
            columns=("time", "dur", "bpm", "share"),
            show="headings",
            selectmode="none",
            height=5,
        )
        seg_tree.heading("time", text="Время")
        seg_tree.heading("dur", text="Длительность")
        seg_tree.heading("bpm", text="BPM")
        seg_tree.heading("share", text="Доля карты")
        seg_tree.column("time", width=180, anchor="center")
        seg_tree.column("dur", width=140, anchor="center")
        seg_tree.column("bpm", width=120, anchor="center")
        seg_tree.column("share", width=120, anchor="center")
        seg_tree.grid(row=1, column=0, sticky="nsew", padx=(10, 0), pady=(0, 8))
        seg_scroll = ttk.Scrollbar(seg_card, orient="vertical", command=seg_tree.yview)
        seg_scroll.grid(row=1, column=1, sticky="ns", padx=(0, 6), pady=(0, 8))
        seg_tree.configure(yscrollcommand=seg_scroll.set)

        def draw_bpm_chart() -> None:
            if not canvas.winfo_exists():
                return
            w = canvas.winfo_width()
            h = canvas.winfo_height()
            if w < 120 or h < 80:
                return
            canvas.delete("all")
            rate = rate_state["rate"]
            series = list(info.get("nps_series") or ())
            if not series:
                canvas.create_text(
                    w / 2, h / 2, text="Недостаточно данных для графика",
                    fill=MUTED, font=("Segoe UI", 9),
                )
                return
            left, right = 42, w - 42
            top, bottom = 18, h - 24
            plot_w = max(1, right - left)
            plot_h = max(1, bottom - top)

            scaled = [
                (int(t / rate), float(nps) * rate, float(bpm) * rate)
                for t, nps, bpm in series
            ]
            t_min = scaled[0][0]
            t_max = max(t_min + 1, scaled[-1][0])
            max_nps = max(1.0, max(p[1] for p in scaled) * 1.15)
            bpms = [p[2] for p in scaled]
            min_bpm = min(bpms)
            max_bpm = max(bpms)
            if max_bpm - min_bpm < 10.0:
                mid_b = (min_bpm + max_bpm) / 2.0
                min_bpm = max(0.0, mid_b - 20.0)
                max_bpm = mid_b + 20.0
            else:
                pad_b = (max_bpm - min_bpm) * 0.15
                min_bpm = max(0.0, min_bpm - pad_b)
                max_bpm = max_bpm + pad_b

            for step in range(5):
                frac = step / 4.0
                gy = bottom - frac * plot_h
                canvas.create_line(left, gy, right, gy, fill=GRID_SOFT, width=1)
                nps_tick = max_nps * frac
                canvas.create_text(
                    left - 6, gy, text=f"{nps_tick:.0f}",
                    fill=MUTED, anchor="e", font=("Segoe UI", 7),
                )
                bpm_tick = min_bpm + (max_bpm - min_bpm) * frac
                canvas.create_text(
                    right + 6, gy, text=f"{bpm_tick:.0f}",
                    fill=BLUE, anchor="w", font=("Segoe UI", 7),
                )

            nps_coords = []
            bpm_coords = []
            pts_meta = []
            for t_ms, nps_val, bpm_val in scaled:
                px = left + ((t_ms - t_min) / (t_max - t_min)) * plot_w
                py_nps = bottom - (nps_val / max_nps) * plot_h
                py_bpm = bottom - ((bpm_val - min_bpm) / max(1.0, max_bpm - min_bpm)) * plot_h
                nps_coords.extend((px, py_nps))
                if bpm_coords:
                    bpm_coords.extend((px, bpm_coords[-1]))
                bpm_coords.extend((px, py_bpm))
                pts_meta.append((px, py_nps, py_bpm, t_ms, nps_val, bpm_val))

            if len(nps_coords) >= 4:
                poly = [left, bottom, *nps_coords, nps_coords[-2], bottom]
                canvas.create_polygon(poly, fill=SELECT_BG, outline="")
                canvas.create_line(*nps_coords, fill=PINK, width=2)
            if len(bpm_coords) >= 4:
                canvas.create_line(*bpm_coords, fill=BLUE, width=2)

            for tick_idx in range(5):
                frac = tick_idx / 4.0
                tx = left + frac * plot_w
                t_val = int(t_min + (t_max - t_min) * frac)
                anchor = "w" if tick_idx == 0 else ("e" if tick_idx == 4 else "center")
                canvas.create_text(
                    tx, bottom + 12, text=format_duration_ms(t_val),
                    fill=MUTED, anchor=anchor, font=("Segoe UI", 7),
                )
            hover_state["points"] = pts_meta

        def on_chart_hover(event) -> None:
            canvas.delete("hover_bpm")
            pts = hover_state.get("points") or ()
            if not pts:
                return
            nearest = min(pts, key=lambda p: abs(p[0] - event.x))
            px, py_nps, _py_bpm, t_ms, nps_val, bpm_val = nearest
            if abs(px - event.x) > 36:
                return
            h = canvas.winfo_height()
            canvas.create_line(
                px, 18, px, max(20, h - 24),
                fill=BORDER, dash=(3, 3), tags="hover_bpm",
            )
            canvas.create_oval(
                px - 4, py_nps - 4, px + 4, py_nps + 4,
                fill=PINK, outline=TEXT, width=1, tags="hover_bpm",
            )
            tip = f"{format_duration_ms(t_ms)} · {nps_val:.1f} клик/с · {bpm_val:.0f} BPM"
            tw = max(120, len(tip) * 6 + 14)
            w = canvas.winfo_width()
            tx = max(8 + tw / 2, min(w - 8 - tw / 2, px))
            ty = max(14, min(h - 38, py_nps - 18))
            canvas.create_rectangle(
                tx - tw / 2, ty - 10, tx + tw / 2, ty + 10,
                fill=TOOLTIP_BG, outline=TOOLTIP_BORDER, width=1, tags="hover_bpm",
            )
            canvas.create_text(
                tx, ty, text=tip, fill=TEXT, font=("Segoe UI Semibold", 8),
                tags="hover_bpm",
            )

        def refresh_rate() -> None:
            rate = rate_state["rate"]
            for r_val, btn in rate_buttons.items():
                active = abs(r_val - rate) < 1e-6
                btn.configure(
                    bg=PINK if active else BG,
                    fg=primary_fg if active else TEXT,
                    activebackground="#ff7fb8" if active else SELECT_BG,
                )
            b_main = float(info.get("bpm_main") or 0) * rate
            b_min = float(info.get("bpm_min") or 0) * rate
            b_max = float(info.get("bpm_max") or 0) * rate
            main_bpm_var.set(f"{b_main:.0f}")
            if abs(b_max - b_min) >= 0.5:
                bpm_range_var.set(f"диапазон {b_min:.0f}–{b_max:.0f}")
            else:
                bpm_range_var.set("постоянный темп")
            peak_nps = float(info.get("peak_nps") or 0) * rate
            peak_nps_var.set(f"{peak_nps:.1f} / с" if peak_nps else "—")
            peak_sub_var.set(
                f"пик: ≈{round(peak_nps)} кликов за 1 сек"
                if peak_nps else ""
            )
            div_label = str(info.get("divisor_label") or "")
            stream_bpm = (float(info.get("peak_nps") or 0) * 15.0) * rate
            stream_var.set(f"{stream_bpm:.0f} BPM" if stream_bpm else "—")
            stream_sub_var.set(
                f"снап {div_label} (по 1/4 стриму)" if div_label else "по пику 1/4"
            )
            avg_nps = float(info.get("avg_nps") or 0) * rate
            dur_ms = int((info.get("duration_ms") or 0) / rate)
            avg_nps_var.set(f"{avg_nps:.1f} / с" if avg_nps else "—")
            avg_sub_var.set(
                f"длит. {format_duration_ms(dur_ms)} · {info.get('hits') or 0} нот"
                if dur_ms else ""
            )

            seg_tree.delete(*seg_tree.get_children())
            segs = list(info.get("bpm_segments") or ())
            total_seg_ms = max(
                1,
                sum(
                    max(0, int(s["end_ms"]) - int(s["start_ms"]))
                    for s in segs
                ),
            )
            for s in segs:
                s0 = int(int(s["start_ms"]) / rate)
                s1 = int(int(s["end_ms"]) / rate)
                dur = max(0, s1 - s0)
                share = (max(0, int(s["end_ms"]) - int(s["start_ms"])) / total_seg_ms) * 100.0
                seg_tree.insert(
                    "", "end",
                    values=(
                        f"{format_duration_ms(s0)} – {format_duration_ms(s1)}",
                        format_duration_ms(dur),
                        f"{float(s['bpm']) * rate:.1f}",
                        f"{share:.0f}%",
                    ),
                )
            draw_bpm_chart()

        def set_rate(r_val: float) -> None:
            rate_state["rate"] = r_val
            refresh_rate()

        for r_val, r_label in rate_specs:
            btn = tk.Button(
                top_inner, text=r_label,
                command=lambda v=r_val: set_rate(v),
                bd=0, highlightthickness=0, relief="flat",
                cursor="hand2", takefocus=0,
                font=("Segoe UI Semibold", 8), padx=10, pady=4,
            )
            btn.pack(side="left", padx=(8 if r_val == 1.0 else 4, 0))
            rate_buttons[r_val] = btn

        footer = tk.Frame(body, bg=BG)
        footer.pack(fill="x", pady=(8, 0))
        ttk.Button(
            footer, text="Закрыть", command=window.destroy,
        ).pack(side="right")

        canvas.bind("<Configure>", lambda _e: draw_bpm_chart())
        canvas.bind("<Motion>", on_chart_hover)
        canvas.bind("<Leave>", lambda _e: canvas.delete("hover_bpm"))
        refresh_rate()
        try:
            window.update_idletasks()
        except tk.TclError:
            pass
        append_log(LOG_PATH, f"Окно «Темп и BPM» открыто за {time.perf_counter() - t0:.4f} с")

    def _show_pp_calculator(
        self,
        summary: Dict[str, object],
        initial_mods: int = 0,
        initial_play: Optional[Dict[str, object]] = None,
    ) -> None:
        t0 = time.perf_counter()
        if not PP_AVAILABLE or not self.osu_dir:
            messagebox.showinfo(
                "PP", "Расчёт PP недоступен", parent=self.root
            )
            return
        folder = str(summary.get("folder") or "").strip("\r\n")
        osu_file = str(summary.get("osu_file") or "").strip("\r\n")
        md5 = str(summary.get("md5") or "")
        if not folder or not osu_file or not md5:
            messagebox.showinfo(
                "PP", "Не найден файл карты для расчёта", parent=self.root
            )
            return

        calculator = PPCalculator(Path(self.osu_dir) / "Songs")
        if calculator.map_path(folder, osu_file) is None:
            messagebox.showinfo(
                "PP", "Файл карты не найден на диске", parent=self.root
            )
            return

        window = self._detail_window("Возможный PP", 780, 730)
        try:
            window.minsize(700, 650)
        except tk.TclError:
            pass
        title = self._map_label(
            summary.get("artist"),
            summary.get("title"),
            md5,
            summary.get("beatmap_id"),
        )
        diff = clean_text(summary.get("diff"))
        self._detail_header(window, title, f"[{diff}]")

        body = tk.Frame(window, bg=BG)
        body.pack(fill="both", expand=True, padx=14, pady=(10, 8))

        mods = {
            "NF": (1, "nf.png"), "EZ": (2, "ez.png"), "HD": (8, "hd.png"),
            "HR": (16, "hr.png"), "SO": (4096, "so.png"),
            "DT": (64, "dt.png"), "HT": (256, "ht.png"),
            "FL": (1024, "fl.png"),
        }
        mod_vars = {
            name: tk.BooleanVar(value=False) for name in mods
        }
        initial = int(initial_mods or 0)
        for name, (bit, _icon) in mods.items():
            if initial & bit:
                mod_vars[name].set(True)
        if initial & (1 << 9):
            mod_vars["DT"].set(True)

        mod_photos: Dict[str, tuple] = {}
        mod_tiles: Dict[str, tk.Label] = {}
        fc_accuracies = (100, 99, 98, 97, 95)
        result_vars = {
            value: tk.StringVar(value="—") for value in fc_accuracies
        }
        stars_var = tk.StringVar(value="—")
        mods_badge_var = tk.StringVar(value="NM")
        info_var = tk.StringVar(value="")
        map_info_var = tk.StringVar(value="")
        if_fc_var = tk.StringVar(value="")

        base_info = calculator.map_info(md5, folder, osu_file, 0)
        base_objects = int(base_info[0]) if base_info else 0
        base_combo = int(base_info[1]) if base_info else 0
        current_state = {"objects": base_objects, "max_combo": base_combo, "ss_pp": None}

        n300_var = tk.StringVar(value="")
        n100_var = tk.StringVar(value="0")
        n50_var = tk.StringVar(value="0")
        miss_var = tk.StringVar(value="0")
        breaks_var = tk.StringVar(value="0")
        combo_var = tk.StringVar(value="")
        accuracy_var = tk.StringVar(value="")
        custom_result_var = tk.StringVar(value="—")
        custom_accuracy_var = tk.StringVar(value="")
        custom_diff_var = tk.StringVar(value="")
        suspend_trace = {"value": False}

        def current_mods() -> int:
            value = 0
            for name, (bit, _icon) in mods.items():
                if mod_vars[name].get():
                    value |= bit
            return value

        def active_mod_names() -> List[str]:
            return [name for name in mods if mod_vars[name].get()]

        def custom_number(variable: tk.StringVar, default: int = 0) -> int:
            raw = str(variable.get()).strip().replace(",", ".")
            if not raw:
                return default
            try:
                return max(0, int(float(raw)))
            except ValueError:
                return default

        def update_mod_tiles() -> None:
            for name, tile in mod_tiles.items():
                if name == "NM":
                    active = current_mods() == 0
                else:
                    active = mod_vars[name].get()
                photos = mod_photos.get(name)
                cfg = {
                    "bg": SELECT_BG if active else CARD,
                    "highlightbackground": PINK if active else BORDER,
                    "fg": TEXT if active else MUTED,
                }
                if photos and photos[0] is not None and photos[1] is not None:
                    cfg["image"] = photos[0 if active else 1]
                tile.configure(**cfg)

        def calculate_custom(*_args) -> None:
            if suspend_trace["value"]:
                return
            selected = current_mods()
            objects = current_state["objects"]
            max_combo = current_state["max_combo"]
            n100 = custom_number(n100_var)
            n50 = custom_number(n50_var)
            misses = custom_number(miss_var)
            breaks = custom_number(breaks_var)
            if str(n300_var.get()).strip():
                n300 = custom_number(n300_var)
            else:
                n300 = max(0, objects - n100 - n50 - misses)
            combo_text = str(combo_var.get()).strip()
            combo = (
                custom_number(combo_var)
                if combo_text
                else max(0, max_combo - breaks)
            )
            accuracy_text = str(accuracy_var.get()).strip()
            if accuracy_text:
                try:
                    accuracy = max(
                        0.0, min(100.0, float(accuracy_text.replace(",", ".")))
                    )
                except ValueError:
                    custom_result_var.set("—")
                    custom_accuracy_var.set("")
                    custom_diff_var.set("")
                    return
                result = calculator.pp_for_map(
                    md5, folder, osu_file, selected, accuracy, combo
                )
                if result is None:
                    custom_result_var.set("—")
                    custom_accuracy_var.set("")
                    custom_diff_var.set("")
                    return
                pp, _stars = result
                custom_result_var.set(f"{pp:.2f} PP")
                custom_accuracy_var.set(
                    f"{i18n.tr('по аккураси ')}{accuracy:.2f}%"
                )
            else:
                result = calculator.pp_for_counts(
                    md5, folder, osu_file, selected,
                    n300, n100, n50, misses, combo,
                )
                if result is None:
                    custom_result_var.set("—")
                    custom_accuracy_var.set("")
                    custom_diff_var.set("")
                    return
                pp, _stars, accuracy = result
                custom_result_var.set(f"{pp:.2f} PP")
                custom_accuracy_var.set(
                    f"{i18n.tr('аккураси ')}{accuracy:.2f}%"
                )
            ss_pp = current_state["ss_pp"]
            if ss_pp is not None and ss_pp > 0:
                delta = pp - ss_pp
                if abs(delta) < 0.05:
                    custom_diff_var.set("максимум (SS)")
                elif delta < 0:
                    custom_diff_var.set(f"{delta:.2f} PP до 100% FC")
                else:
                    custom_diff_var.set(f"+{delta:.2f} PP к 100% FC")
            else:
                custom_diff_var.set("")

        def refresh(*args) -> None:
            selected = current_mods()
            names = active_mod_names()
            mods_badge_var.set(" ".join(names) if names else "NM")
            m_info = calculator.map_info(md5, folder, osu_file, selected)
            if m_info:
                current_state["objects"] = int(m_info[0])
                current_state["max_combo"] = int(m_info[1])
            objects = current_state["objects"]
            max_combo = current_state["max_combo"]
            map_info_var.set(
                f"{i18n.tr('Объектов: ')}{fmt_int(objects)} · "
                f"{i18n.tr('макс. комбо: ')}{fmt_int(max_combo)}x"
            )
            stars = None
            ss_pp = None
            for accuracy in fc_accuracies:
                result = calculator.pp_for_map(
                    md5, folder, osu_file, selected, accuracy, max_combo
                )
                if result is None:
                    result_vars[accuracy].set("—")
                    continue
                pp, star_value = result
                stars = star_value if stars is None else stars
                if accuracy == 100:
                    ss_pp = pp
                result_vars[accuracy].set(f"{pp:.0f}")
            current_state["ss_pp"] = ss_pp
            stars_var.set(f"{stars:.2f}★" if stars is not None else "—")
            update_mod_tiles()
            tempo = self._beatmap_tempo(summary) or {}
            bpm = float(tempo.get("bpm_main") or 0)
            if selected & (64 | (1 << 9)):
                bpm *= 1.5
            elif selected & 256:
                bpm *= 0.75
            od_val = summary.get("od")
            od_str = ""
            if od_val is not None:
                od_num = float(od_val)
                if selected & 16:
                    od_num = min(10.0, od_num * 1.4)
                elif selected & 2:
                    od_num *= 0.5
                od_str = f"OD {od_num:.1f}"
            bpm_str = f"BPM {bpm:.0f}" if bpm > 0 else ""
            info_var.set(" · ".join(part for part in (od_str, bpm_str) if part))
            if initial_play is not None:
                p_acc = initial_play.get("accuracy")
                if p_acc is not None:
                    fc_res = calculator.pp_for_map(
                        md5, folder, osu_file, selected, float(p_acc), max_combo
                    )
                    if fc_res is not None:
                        if_fc_var.set(
                            f"if FC ({float(p_acc):.2f}%): {fc_res[0]:.2f} PP"
                        )
                    else:
                        if_fc_var.set("")
            calculate_custom()

        def apply_preset(mode: str) -> None:
            suspend_trace["value"] = True
            try:
                if mode == "from_play" and initial_play is not None:
                    p300 = initial_play.get("c300")
                    p100 = initial_play.get("c100")
                    p50 = initial_play.get("c50")
                    pmiss = initial_play.get("miss")
                    pcombo = initial_play.get("combo")
                    n300_var.set("" if p300 is None else str(int(p300)))
                    n100_var.set(str(int(p100 or 0)))
                    n50_var.set(str(int(p50 or 0)))
                    miss_var.set(str(int(pmiss or 0)))
                    breaks_var.set("0")
                    combo_var.set("" if not pcombo else str(int(pcombo)))
                    accuracy_var.set("")
                elif mode == "fc":
                    n300_var.set("")
                    n100_var.set("0")
                    n50_var.set("0")
                    miss_var.set("0")
                    breaks_var.set("0")
                    combo_var.set("")
                    accuracy_var.set("")
                elif mode == "1miss":
                    n300_var.set("")
                    n100_var.set("0")
                    n50_var.set("0")
                    miss_var.set("1")
                    breaks_var.set("0")
                    combo_var.set(
                        str(max(1, current_state["max_combo"] // 2))
                    )
                    accuracy_var.set("")
                else:
                    n300_var.set("")
                    n100_var.set("0")
                    n50_var.set("0")
                    miss_var.set("0")
                    breaks_var.set("0")
                    combo_var.set("")
                    accuracy_var.set("")
            finally:
                suspend_trace["value"] = False
            calculate_custom()

        def reset_mods() -> None:
            for variable in mod_vars.values():
                variable.set(False)
            refresh()
        try:
            window.update_idletasks()
        except tk.TclError:
            pass
        append_log(LOG_PATH, f"Окно «Калькулятор PP» открыто за {time.perf_counter() - t0:.4f} с")

        def toggle(name: str) -> None:
            mod_vars[name].set(not mod_vars[name].get())
            if mod_vars[name].get():
                if name == "DT":
                    mod_vars["HT"].set(False)
                elif name == "HT":
                    mod_vars["DT"].set(False)
                elif name == "HR":
                    mod_vars["EZ"].set(False)
                elif name == "EZ":
                    mod_vars["HR"].set(False)
            refresh()
        try:
            window.update_idletasks()
        except tk.TclError:
            pass
        append_log(LOG_PATH, f"Окно «Калькулятор PP» открыто за {time.perf_counter() - t0:.4f} с")

        stats_card = tk.Frame(
            body, bg=CARD, highlightbackground=BORDER, highlightthickness=1
        )
        stats_card.pack(fill="x")
        stats_inner = tk.Frame(stats_card, bg=CARD)
        stats_inner.pack(fill="x", padx=14, pady=10)
        stats_inner.columnconfigure(1, weight=1)

        left_top = tk.Frame(stats_inner, bg=CARD)
        left_top.grid(row=0, column=0, sticky="w")
        tk.Label(
            left_top, text=i18n.tr("Сложность"), bg=CARD, fg=MUTED,
            font=("Segoe UI", 8), anchor="w",
        ).pack(anchor="w")
        star_row = tk.Frame(left_top, bg=CARD)
        star_row.pack(anchor="w", pady=(1, 2))
        tk.Label(
            star_row, textvariable=stars_var, bg=CARD, fg=PINK,
            font=("Segoe UI Semibold", 20), anchor="w",
        ).pack(side="left")
        tk.Label(
            star_row, textvariable=mods_badge_var, bg=SELECT_BG, fg=TEXT,
            font=("Segoe UI Semibold", 9), padx=8, pady=2,
        ).pack(side="left", padx=(10, 0), pady=(2, 0))
        tk.Label(
            left_top, textvariable=info_var, bg=CARD, fg=MUTED,
            font=("Segoe UI", 8), anchor="w",
        ).pack(anchor="w")

        right_top = tk.Frame(stats_inner, bg=CARD)
        right_top.grid(row=0, column=1, sticky="e")
        tk.Label(
            right_top, textvariable=map_info_var, bg=CARD, fg=MUTED,
            font=("Segoe UI", 8), anchor="e",
        ).pack(anchor="e")
        if initial_play is not None:
            p_acc = initial_play.get("accuracy")
            p_combo = int(initial_play.get("combo") or 0)
            p_miss = int(initial_play.get("miss") or 0)
            p_pp = initial_play.get("pp")
            p_acc_txt = f"{float(p_acc):.2f}%" if p_acc is not None else "—"
            p_pp_txt = (
                f"{float(p_pp):.1f} PP" if p_pp is not None else "PP —"
            )
            tk.Label(
                right_top,
                text=(
                    f"Попытка: {p_pp_txt} · {p_acc_txt} · "
                    f"{p_combo}x · {p_miss} miss"
                ),
                bg=CARD, fg=TEXT, font=("Segoe UI", 8), anchor="e",
            ).pack(anchor="e", pady=(4, 0))
            tk.Label(
                right_top, textvariable=if_fc_var, bg=CARD, fg=PINK,
                font=("Segoe UI Semibold", 9), anchor="e",
            ).pack(anchor="e", pady=(2, 0))

        mods_card = tk.Frame(
            body, bg=CARD, highlightbackground=BORDER, highlightthickness=1
        )
        mods_card.pack(fill="x", pady=(8, 0))
        mods_inner = tk.Frame(mods_card, bg=CARD)
        mods_inner.pack(fill="x", padx=14, pady=10)
        mods_head = tk.Frame(mods_inner, bg=CARD)
        mods_head.pack(fill="x")
        tk.Label(
            mods_head, text=i18n.tr("Моды"), bg=CARD, fg=TEXT,
            font=("Segoe UI Semibold", 10),
        ).pack(side="left")
        tk.Label(
            mods_head, text=i18n.tr("нажмите на иконку для переключения"),
            bg=CARD, fg=MUTED, font=("Segoe UI", 8),
        ).pack(side="right")
        mod_row = tk.Frame(mods_inner, bg=CARD)
        mod_row.pack(fill="x", pady=(6, 0))
        for column in range(len(mods) + 1):
            mod_row.columnconfigure(column, weight=1, uniform="modtile")

        def make_mod_photo(icon_name: str, dim: bool):
            return self._mod_icon_photo(icon_name, (54, 38), dim)

        for name, (_bit, icon_name) in mods.items():
            mod_photos[name] = (
                make_mod_photo(icon_name, False),
                make_mod_photo(icon_name, True),
            )
        mod_photos["NM"] = (
            make_mod_photo("nm.png", False),
            make_mod_photo("nm.png", True),
        )

        def bind_mod_tile(tile: tk.Label, action) -> None:
            tile.bind("<Button-1>", lambda _event: action())
            tile.bind("<Return>", lambda _event: action())
            tile.bind("<space>", lambda _event: action())

        for index, name in enumerate(mods):
            tile = tk.Label(
                mod_row, image=mod_photos[name][1], text=name,
                compound="top", bg=CARD, fg=MUTED,
                font=("Segoe UI", 8, "bold"), bd=0,
                highlightthickness=2, highlightbackground=BORDER,
                padx=2, pady=3, cursor="hand2", takefocus=1,
            )
            tile.grid(row=0, column=index, padx=2, pady=2, sticky="ew")
            bind_mod_tile(tile, lambda n=name: toggle(n))
            mod_tiles[name] = tile

        nm_tile = tk.Label(
            mod_row, image=mod_photos["NM"][1], text="NM",
            compound="top", bg=CARD, fg=MUTED,
            font=("Segoe UI", 8, "bold"), bd=0,
            highlightthickness=2, highlightbackground=BORDER,
            padx=2, pady=3, cursor="hand2", takefocus=1,
        )
        nm_tile.grid(row=0, column=len(mods), padx=(6, 2), pady=2, sticky="ew")
        bind_mod_tile(nm_tile, reset_mods)
        mod_tiles["NM"] = nm_tile

        table = tk.Frame(
            body, bg=CARD, highlightbackground=BORDER, highlightthickness=1
        )
        table.pack(fill="x", pady=(8, 0))
        table_head = tk.Frame(table, bg=CARD)
        table_head.pack(fill="x", padx=14, pady=(8, 4))
        tk.Label(
            table_head, text=i18n.tr("PP при полном комбо"), bg=CARD, fg=TEXT,
            font=("Segoe UI Semibold", 10),
        ).pack(side="left")
        tk.Label(
            table_head, text="нажмите на карточку, чтобы подставить в расчёт",
            bg=CARD, fg=MUTED, font=("Segoe UI", 8),
        ).pack(side="right")
        fc_grid = tk.Frame(table, bg=CARD)
        fc_grid.pack(fill="x", padx=12, pady=(0, 10))
        for column in range(len(fc_accuracies)):
            fc_grid.columnconfigure(column, weight=1, uniform="ppcalc")

        def use_fc_acc(acc_val: int) -> None:
            suspend_trace["value"] = True
            try:
                accuracy_var.set(str(acc_val))
                combo_var.set("")
                breaks_var.set("0")
                miss_var.set("0")
            finally:
                suspend_trace["value"] = False
            calculate_custom()

        for column, accuracy in enumerate(fc_accuracies):
            tile_bg = SELECT_BG if accuracy == 100 else BG
            cell = tk.Frame(
                fc_grid, bg=tile_bg, highlightbackground=BORDER,
                highlightthickness=1, cursor="hand2",
            )
            cell.grid(row=0, column=column, padx=3, sticky="ew")
            lbl_acc = tk.Label(
                cell, text=f"{accuracy}%", bg=tile_bg, fg=MUTED,
                font=("Segoe UI Semibold", 9), cursor="hand2",
            )
            lbl_acc.pack(pady=(6, 0))
            lbl_pp = tk.Label(
                cell, textvariable=result_vars[accuracy], bg=tile_bg, fg=PINK,
                font=("Segoe UI Semibold", 16), cursor="hand2",
            )
            lbl_pp.pack()
            lbl_unit = tk.Label(
                cell, text="PP", bg=tile_bg, fg=MUTED,
                font=("Segoe UI", 7), cursor="hand2",
            )
            lbl_unit.pack(pady=(0, 6))
            for w in (cell, lbl_acc, lbl_pp, lbl_unit):
                w.bind("<Button-1>", lambda _e, a=accuracy: use_fc_acc(a))

        score_card = tk.Frame(
            body, bg=CARD, highlightbackground=BORDER, highlightthickness=1
        )
        score_card.pack(fill="x", pady=(8, 0))
        score_head = tk.Frame(score_card, bg=CARD)
        score_head.pack(fill="x", padx=12, pady=(8, 0))
        tk.Label(
            score_head, text=i18n.tr("Свой расчёт"), bg=CARD, fg=TEXT,
            font=("Segoe UI Semibold", 10),
        ).pack(side="left")

        preset_bar = tk.Frame(score_head, bg=CARD)
        preset_bar.pack(side="right")
        if initial_play is not None:
            ttk.Button(
                preset_bar, text="Из попытки",
                command=lambda: apply_preset("from_play"),
            ).pack(side="left", padx=(0, 4))
        ttk.Button(
            preset_bar, text="FC",
            command=lambda: apply_preset("fc"),
        ).pack(side="left", padx=(0, 4))
        ttk.Button(
            preset_bar, text="1 miss",
            command=lambda: apply_preset("1miss"),
        ).pack(side="left", padx=(0, 4))
        ttk.Button(
            preset_bar, text="Сброс",
            command=lambda: apply_preset("reset"),
        ).pack(side="left")

        score_inner = tk.Frame(score_card, bg=CARD)
        score_inner.pack(fill="x", padx=12, pady=(6, 10))
        for column in range(4):
            score_inner.columnconfigure(column, weight=1, uniform="scorecalc")

        fields = (
            ("300", n300_var), ("100", n100_var), ("50", n50_var),
            ("Миссы", miss_var), ("Слайдер-брейки", breaks_var),
            ("Комбо", combo_var), ("Аккураси %", accuracy_var),
        )
        for index, (label, variable) in enumerate(fields):
            row, column = divmod(index, 4)
            cell = tk.Frame(score_inner, bg=CARD)
            cell.grid(
                row=row, column=column, sticky="ew",
                padx=(0, 10), pady=(0, 6),
            )
            tk.Label(
                cell, text=i18n.tr(label), bg=CARD, fg=MUTED,
                font=("Segoe UI", 8), anchor="w",
            ).pack(fill="x")
            entry = ttk.Entry(cell, textvariable=variable, width=10)
            entry.pack(fill="x", pady=(2, 0))
            entry.bind("<Return>", calculate_custom)
            variable.trace_add("write", calculate_custom)

        result_box = tk.Frame(
            score_inner, bg=BG, highlightbackground=BORDER, highlightthickness=1
        )
        result_box.grid(row=1, column=3, sticky="nsew", padx=(0, 10), pady=(0, 6))
        tk.Label(
            result_box, textvariable=custom_result_var, bg=BG, fg=PINK,
            font=("Segoe UI Semibold", 13), anchor="center",
        ).pack(pady=(6, 0))
        tk.Label(
            result_box, textvariable=custom_accuracy_var, bg=BG, fg=MUTED,
            font=("Segoe UI", 8), anchor="center",
        ).pack()
        tk.Label(
            result_box, textvariable=custom_diff_var, bg=BG, fg=MUTED,
            font=("Segoe UI", 7), anchor="center",
        ).pack(pady=(0, 4))

        tk.Label(
            score_inner,
            text="300 пусто = авто · комбо пусто = макс. − слайдер-брейки · пересчёт автоматический",
            bg=CARD, fg=MUTED, font=("Segoe UI", 8), anchor="w",
        ).grid(row=2, column=0, columnspan=4, sticky="w", pady=(2, 0))

        footer = tk.Frame(body, bg=BG)
        footer.pack(fill="x", pady=(8, 0))
        ttk.Button(
            footer, text="Посчитать", command=calculate_custom,
        ).pack(side="left")
        ttk.Button(
            footer, text="Закрыть", command=window.destroy,
        ).pack(side="right")

        if initial_play is not None:
            suspend_trace["value"] = True
            try:
                p300 = initial_play.get("c300")
                p100 = initial_play.get("c100")
                p50 = initial_play.get("c50")
                pmiss = initial_play.get("miss")
                pcombo = initial_play.get("combo")
                n300_var.set("" if p300 is None else str(int(p300)))
                n100_var.set(str(int(p100 or 0)))
                n50_var.set(str(int(p50 or 0)))
                miss_var.set(str(int(pmiss or 0)))
                combo_var.set("" if not pcombo else str(int(pcombo)))
            finally:
                suspend_trace["value"] = False

        refresh()
        try:
            window.update_idletasks()
        except tk.TclError:
            pass
        append_log(LOG_PATH, f"Окно «Калькулятор PP» открыто за {time.perf_counter() - t0:.4f} с")

    def _show_attempt_stats(
        self,
        play: Dict[str, object],
        summary: Dict[str, object],
    ) -> None:
        window = self._detail_window("Статистика попытки", 1080, 740)
        title = self._map_label(
            summary.get("artist"),
            summary.get("title"),
            summary.get("md5"),
            summary.get("beatmap_id"),
        )
        diff = clean_text(summary.get("diff"))
        completed = int(play.get("completed") or 0)
        subtitle = (
            f"[{diff}] · {self._attempt_time(str(play.get('played_at') or ''))} · "
            f"{'завершена' if completed else 'не завершена'}"
        )
        self._detail_header(window, title, subtitle)

        body = tk.Frame(window, bg=BG)
        body.pack(fill="both", expand=True, padx=12, pady=10)

        def number(value, digits=1, suffix=""):
            if value is None:
                return "—"
            return f"{float(value):.{digits}f}{suffix}"

        self._metric_row(body, [
            (fmt_int(int(play.get("score") or 0)), "счёт"),
            (number(play.get("accuracy"), 2, "%"), "аккураси"),
            ("≈ " + number(play.get("accuracy_od8"), 2, "%"),
             f"аккураси при OD {self.target_od:g}"),
            (number(play.get("hit_rate"), 2, "%"), "попаданий"),
        ])
        tk.Frame(body, bg=BG, height=6).pack(fill="x")
        self._metric_row(body, [
            (fmt_int(int(play.get("combo") or 0)) + "x", "комбо"),
            (fmt_int(int(play.get("miss") or 0)), "промахов"),
            (number(play.get("ur"), 1), "UR"),
            (self._pp_label(
                play.get("pp"), summary.get("ranked_status")
             ), "PP"),
        ])

        details_row = tk.Frame(body, bg=BG)
        details_row.pack(fill="x", pady=(8, 0))
        details_row.columnconfigure(0, weight=1)
        details_row.rowconfigure(0, weight=1)
        details = tk.Frame(
            details_row, bg=CARD, highlightbackground=BORDER, highlightthickness=1
        )
        details.grid(row=0, column=0, sticky="nsew")
        duration = int(play.get("duration_ms") or 0)
        total_length = int(summary.get("total_time_ms") or 0)
        if duration and total_length:
            progress = f"{format_duration_ms(duration)} / {format_duration_ms(total_length)}"
        elif duration:
            progress = format_duration_ms(duration)
        elif total_length:
            progress = f"— / {format_duration_ms(total_length)}"
        else:
            progress = "—"
        bpm_var = tk.StringVar(value=self._tempo_short_text(summary))
        map_set_id = self._map_set_id(summary)
        source = str(play.get("source") or "")
        if source.startswith("live"):
            source_label = "live-трекер"
        elif source.startswith("replay"):
            source_label = "replays (.osr)"
        else:
            source_label = "scores.db"
        reason = str(play.get("end_reason") or "")
        if reason == "fail":
            reason_text = "фейл"
        elif reason == "exit":
            reason_text = "выход"
        else:
            reason_text = "завершена" if completed else "не завершена"
        judged = (
            int(play.get("c300") or 0)
            + int(play.get("c100") or 0)
            + int(play.get("c50") or 0)
            + int(play.get("miss") or 0)
        )
        object_count = 0
        map_folder = str(summary.get("folder") or "").strip("\r\n")
        map_file = str(summary.get("osu_file") or "").strip("\r\n")
        if self.osu_dir and map_folder and map_file:
            object_count = read_object_count(
                Path(self.osu_dir) / "Songs" / map_folder / map_file
            )
        objects_text = (
            f"{fmt_int(judged)} / {fmt_int(object_count)}"
            if object_count else fmt_int(judged)
        )
        live_source = source.startswith("live")
        info = [
            ("Игрок", display_player_name(play.get("player")) or "—"),
            ("Моды", mods_to_str(int(play.get("mods") or 0))),
            ("Скин", clean_text(play.get("skin")) or "—"),
            ("Пройдено", progress),
            ("Результат", reason_text),
            ("Объектов", objects_text),
            ("BPM", bpm_var),
            ("300 / 100 / 50", f"{int(play.get('c300') or 0)} / "
                               f"{int(play.get('c100') or 0)} / {int(play.get('c50') or 0)}"),
            ("Промахи", fmt_int(int(play.get("miss") or 0))),
            ("Слайдер-брейки", fmt_int(int(play.get("slider_breaks") or 0))
             if live_source else "—"),
            ("Ранние 100/50", fmt_int(int(play.get("early_hits") or 0))
             if live_source else "—"),
            ("Поздние 100/50", fmt_int(int(play.get("late_hits") or 0))
             if live_source else "—"),
            ("Источник", source_label),
            ("ID карты", str(map_set_id) if map_set_id else "—"),
        ]
        inner = tk.Frame(details, bg=CARD)
        inner.pack(fill="x", expand=True, padx=12, pady=9)
        for index, (label, value) in enumerate(info):
            row, column = divmod(index, 2)
            tk.Label(
                inner, text=i18n.tr(label) + ":", bg=CARD, fg=MUTED,
                font=("Segoe UI", 8), anchor="w",
            ).grid(row=row, column=column * 2, sticky="w", padx=(0, 5), pady=2)
            if label == "BPM":
                value_label = tk.Label(
                    inner, textvariable=value, bg=CARD, fg=TEXT,
                    font=("Segoe UI", 8), anchor="w", justify="left",
                    wraplength=340,
                )
            else:
                value_label = tk.Label(
                    inner, text=value, bg=CARD, fg=TEXT,
                    font=("Segoe UI", 8), anchor="w", justify="left",
                    wraplength=340,
                )
            value_label.grid(
                row=row, column=column * 2 + 1, sticky="w",
                padx=(0, 24), pady=2,
            )

        preview_canvas = tk.Canvas(
            details_row, bg="#14141a", width=380, height=220,
            highlightbackground=BORDER, highlightcolor=BORDER,
            highlightthickness=1, takefocus=0,
        )
        preview_canvas.grid(row=0, column=1, sticky="ns", padx=(8, 0))

        def draw_background(event=None) -> None:
            width = preview_canvas.winfo_width()
            height = preview_canvas.winfo_height()
            if width < 20 or height < 20:
                return
            size = (width, height)
            if getattr(preview_canvas, "_bg_size", None) == size:
                return
            preview_canvas._bg_size = size
            preview_canvas.delete("all")
            image = self._beatmap_background_image(summary)
            if image is None:
                preview_canvas.create_text(
                    width / 2, height / 2, text="Фон карты не найден",
                    fill=MUTED, font=("Segoe UI", 9),
                )
                return
            try:
                from PIL import Image, ImageOps, ImageTk
                photo = ImageTk.PhotoImage(
                    ImageOps.fit(image, (width, height), Image.LANCZOS)
                )
            except Exception:
                preview_canvas.create_text(
                    width / 2, height / 2, text="Фон карты не найден",
                    fill=MUTED, font=("Segoe UI", 9),
                )
                return
            preview_canvas.image = photo
            preview_canvas.create_image(0, 0, image=photo, anchor="nw")

        preview_canvas.bind("<Configure>", draw_background)
        window.after(60, draw_background)

        bottom_bar = tk.Frame(body, bg=BG)
        bottom_bar.pack(side="bottom", fill="x")

        chart_card = tk.Frame(
            body, bg=CARD, highlightbackground=BORDER, highlightthickness=1
        )
        chart_card.pack(fill="both", expand=True, pady=(8, 0))
        chart_head = tk.Frame(chart_card, bg=CARD)
        chart_head.pack(fill="x", padx=12, pady=(8, 0))
        tk.Label(
            chart_head,
            text=i18n.tr("Причины промахов и потерь комбо"),
            bg=CARD, fg=TEXT, font=("Segoe UI Semibold", 10), anchor="w",
        ).pack(side="left")
        controls = tk.Frame(chart_head, bg=CARD)
        controls.pack(side="right")
        timeline_var = tk.BooleanVar(value=False)
        view_button = ttk.Button(
            controls, text=i18n.tr("Вид") + " ▾",
        )
        view_button.pack(side="right", padx=(0, 6))
        view_popup_state = {"popup": None}

        def toggle_timeline_from_menu() -> None:
            on_timeline_toggle()
            popup = view_popup_state["popup"]
            if popup is not None:
                popup.close()

        def show_view_menu() -> None:
            popup = view_popup_state["popup"]
            if popup is not None and popup.window is not None:
                popup.close()
                return
            popup = DarkPopup(self.root, anchor=view_button)
            view_popup_state["popup"] = popup
            popup.show([
                (
                    "check",
                    i18n.tr("Таймлайн"),
                    timeline_var,
                    toggle_timeline_from_menu,
                ),
            ])

        view_button.configure(command=show_view_menu)

        def close_view_popup(event=None) -> None:
            if (
                event is not None
                and getattr(event, "widget", None) is not window
            ):
                return
            popup = view_popup_state["popup"]
            if popup is not None:
                popup.close()

        window.bind("<Destroy>", close_view_popup, add="+")
        next_event_button = ttk.Button(controls, text="⏭", width=3)
        prev_event_button = ttk.Button(controls, text="⏮", width=3)
        reset_button = ttk.Button(controls, text="↺", width=3)
        play_button = ttk.Button(controls, text="▶", width=3)
        canvas = tk.Canvas(
            chart_card, bg=CARD, highlightthickness=0, height=188
        )
        canvas.pack(fill="both", expand=True, padx=10, pady=(2, 8))

        total_length = int(summary.get("total_time_ms") or 0)
        duration = int(play.get("duration_ms") or 0)
        if duration and total_length:
            end_progress = max(0.02, min(1.0, duration / total_length))
        else:
            end_progress = 1.0
        counts = {
            "miss": int(play.get("miss") or 0),
            "break": int(play.get("slider_breaks") or 0),
            "early": int(play.get("early_hits") or 0),
            "late": int(play.get("late_hits") or 0),
        }
        specs = (
            ("miss", "Промахи", RED, "above"),
            ("break", "Слайдер-брейки", ORANGE, "below"),
            ("early", "Ранние 100/50", BLUE, "above"),
            ("late", "Поздние 100/50", PURPLE, "below"),
        )
        state = {
            "progress": 0.0,
            "end": end_progress,
            "playing": False,
            "job": None,
            "started": 0.0,
            "progress_start": 0.0,
            "events": [],
            "size": (0, 0),
        }

        def build_events() -> None:
            seed_base = "|".join(
                str(play.get(key) or "")
                for key in ("md5", "score", "ticks", "played_at")
            )
            events = []
            for key, label, color, side in specs:
                count = counts[key]
                rng = random.Random(f"{seed_base}|{key}")
                for _ in range(count):
                    pos = max(0.02, min(0.98, rng.random()))
                    events.append({
                        "key": key,
                        "label": i18n.tr(label),
                        "pos": pos * end_progress,
                        "color": color,
                        "side": side,
                    })
            events.sort(key=lambda event: event["pos"])
            state["events"] = events

        def draw_timeline() -> None:
            if not canvas.winfo_exists():
                return
            width = canvas.winfo_width()
            height = canvas.winfo_height()
            if width < 120 or height < 70:
                return
            canvas.chart_bars = []
            canvas.chart_bar_boxes = []
            canvas.delete("all")
            left, right = 28, width - 28
            span_w = right - left
            if span_w <= 20:
                return
            track_y = max(92, height - 46)
            track_h = 8
            track_cy = track_y + track_h / 2
            length = total_length or duration

            slot = span_w / len(specs)
            card_gap = 6
            for index, (key, label, color, _side) in enumerate(specs):
                reached = sum(
                    1
                    for ev in state["events"]
                    if ev["key"] == key
                    and ev["pos"] <= float(state["progress"]) + 1e-9
                )
                cx0 = left + slot * index + (card_gap / 2 if index > 0 else 0)
                cx1 = left + slot * (index + 1) - (card_gap / 2 if index < len(specs) - 1 else 0)
                canvas.create_rectangle(
                    cx0, 8, cx1, 34,
                    fill=BG, outline=BORDER, width=1,
                )
                canvas.create_rectangle(
                    cx0, 8, cx0 + 3, 34,
                    fill=color, outline="",
                )
                canvas.create_text(
                    cx0 + 11, 21,
                    text=i18n.tr(label),
                    fill=MUTED, anchor="w", font=("Segoe UI", 8),
                )
                val_fill = TEXT if counts[key] > 0 else MUTED
                canvas.create_text(
                    cx1 - 9, 21,
                    text=f"{reached}/{counts[key]}",
                    fill=val_fill, anchor="e", font=("Segoe UI Semibold", 8),
                )

            if length > 0:
                step_count = max(2, min(6, int(span_w // 120)))
                for s_idx in range(1, step_count):
                    frac = s_idx / step_count
                    tx = left + span_w * frac
                    canvas.create_line(
                        tx, track_cy - 18, tx, track_cy + 14,
                        fill=GRID_SOFT, width=1,
                    )
                    canvas.create_text(
                        tx, track_y + track_h + 10,
                        text=format_duration_ms(int(length * frac)),
                        fill=MUTED, anchor="center", font=("Segoe UI", 7),
                    )

            canvas.create_line(
                left, track_cy, right, track_cy,
                fill=BORDER, width=track_h + 2, capstyle="round",
            )
            canvas.create_line(
                left, track_cy, right, track_cy,
                fill=TRACK, width=track_h, capstyle="round",
            )
            progress = max(
                0.0, min(1.0, float(state["progress"]))
            )
            x = left + span_w * progress
            if x > left:
                canvas.create_line(
                    left, track_cy, x, track_cy,
                    fill=PINK, width=track_h, capstyle="round",
                )
            if end_progress < 0.999:
                end_x = left + span_w * end_progress
                canvas.create_line(
                    end_x, track_cy - 11, end_x, track_cy + 11,
                    fill=RED, width=2,
                )
                end_lbl_x = min(right - 14, max(left + 14, end_x))
                canvas.create_text(
                    end_lbl_x, track_cy + 18,
                    text=format_duration_ms(duration) if duration else "✕",
                    fill=RED, anchor="center", font=("Segoe UI Semibold", 7),
                )

            for ev in state["events"]:
                ev_x = left + span_w * ev["pos"]
                reached = ev["pos"] <= progress + 1e-9
                color = ev["color"] if reached else BORDER
                if ev["side"] == "above":
                    top = track_cy - (22 if ev["key"] == "miss" else 16)
                    bottom = track_cy - 5
                    tip_y = top
                else:
                    top = track_cy + 5
                    bottom = track_cy + (20 if ev["key"] == "break" else 14)
                    tip_y = bottom
                canvas.create_line(
                    ev_x, top, ev_x, bottom,
                    fill=color, width=2 if reached else 1,
                )
                r = 3.5 if reached else 2.2
                canvas.create_oval(
                    ev_x - r, tip_y - r, ev_x + r, tip_y + r,
                    fill=color, outline=CARD if reached else "", width=1,
                )
                ev_time = (
                    format_duration_ms(int(length * ev["pos"]))
                    if length > 0
                    else ""
                )
                ev_text = (
                    f"{ev['label']} · {ev_time}" if ev_time else ev["label"]
                )
                canvas.chart_bars.append((ev_text, ev_x, tip_y))
                canvas.chart_bar_boxes.append((
                    ev_x - 6,
                    min(top, bottom) - 5,
                    ev_x + 6,
                    max(top, bottom) + 5,
                ))

            canvas.create_line(
                x, track_cy - 26, x, track_cy - 9,
                fill=TEXT, width=2,
            )
            canvas.create_line(
                x, track_cy + 9, x, track_cy + 20,
                fill=TEXT, width=2,
            )
            canvas.create_oval(
                x - 7, track_cy - 7, x + 7, track_cy + 7,
                fill=PINK, outline=TEXT, width=2,
            )
            canvas.create_oval(
                x - 2.5, track_cy - 2.5, x + 2.5, track_cy + 2.5,
                fill="#ffffff", outline="",
            )

            cur_ms = int(length * progress) if length > 0 else 0
            cur_text = (
                f"{format_duration_ms(cur_ms)} / {format_duration_ms(length)}"
                if length > 0
                else format_duration_ms(cur_ms)
            )
            pill_w = max(56, len(cur_text) * 6 + 14)
            pill_x = max(
                left + pill_w / 2,
                min(right - pill_w / 2, x),
            )
            pill_y = track_cy - 37
            canvas.create_rectangle(
                pill_x - pill_w / 2, pill_y - 9,
                pill_x + pill_w / 2, pill_y + 9,
                fill=SELECT_BG, outline=PINK, width=1,
            )
            canvas.create_text(
                pill_x, pill_y,
                text=cur_text,
                fill=TEXT, anchor="center", font=("Segoe UI Semibold", 8),
            )

            canvas.create_text(
                left, track_y + track_h + 10, text="0:00",
                fill=MUTED, anchor="w", font=("Segoe UI", 8),
            )
            if length:
                canvas.create_text(
                    right, track_y + track_h + 10,
                    text=format_duration_ms(length),
                    fill=MUTED, anchor="e", font=("Segoe UI", 8),
                )
            if not state["events"]:
                canvas.create_text(
                    (left + right) / 2, track_cy - 20,
                    text="Нет live-данных о причинах",
                    fill=MUTED, font=("Segoe UI", 8),
                )

        def update_play_button() -> None:
            play_button.configure(
                text="⏸" if state["playing"] else "▶"
            )

        def cancel_job() -> None:
            job = state.get("job")
            if job:
                try:
                    canvas.after_cancel(job)
                except tk.TclError:
                    pass
                state["job"] = None

        def tick() -> None:
            state["job"] = None
            if (
                not state["playing"]
                or not timeline_var.get()
                or not canvas.winfo_exists()
            ):
                return
            elapsed = time.perf_counter() - state["started"]
            span = max(0.001, state["end"] - state["progress_start"])
            progress = state["progress_start"] + min(
                1.0, elapsed / 8.0
            ) * span
            if progress >= state["end"]:
                progress = state["end"]
                state["playing"] = False
                update_play_button()
            state["progress"] = progress
            draw_timeline()
            if state["playing"]:
                state["job"] = canvas.after(40, tick)

        def toggle_play() -> None:
            if not timeline_var.get() or not canvas.winfo_exists():
                return
            if state["playing"]:
                state["playing"] = False
                cancel_job()
                update_play_button()
                return
            if state["progress"] >= state["end"] - 1e-9:
                state["progress"] = 0.0
            state["playing"] = True
            state["started"] = time.perf_counter()
            state["progress_start"] = state["progress"]
            cancel_job()
            state["job"] = canvas.after(40, tick)
            update_play_button()

        def reset_timeline() -> None:
            state["playing"] = False
            cancel_job()
            state["progress"] = 0.0
            update_play_button()
            draw_timeline()

        def seek(event) -> None:
            if not timeline_var.get():
                return
            width = canvas.winfo_width()
            left, right = 26, width - 26
            if right <= left:
                return
            frac = (event.x - left) / (right - left)
            state["progress"] = max(
                0.0, min(state["end"], frac)
            )
            state["playing"] = False
            cancel_job()
            update_play_button()
            draw_timeline()

        def redraw_chart() -> None:
            if timeline_var.get():
                draw_timeline()
            else:
                self._draw_attempt_reasons(canvas, play)

        def jump_event(direction: int) -> None:
            if not timeline_var.get() or not state["events"]:
                return
            cur = float(state["progress"])
            eps = 1e-4
            if direction > 0:
                candidates = [ev["pos"] for ev in state["events"] if ev["pos"] > cur + eps]
                target_pos = candidates[0] if candidates else state["events"][0]["pos"]
            else:
                candidates = [ev["pos"] for ev in state["events"] if ev["pos"] < cur - eps]
                target_pos = candidates[-1] if candidates else state["events"][-1]["pos"]
            state["playing"] = False
            cancel_job()
            state["progress"] = target_pos
            update_play_button()
            draw_timeline()

        def on_timeline_toggle() -> None:
            if timeline_var.get():
                next_event_button.pack(side="right", padx=(0, 4))
                prev_event_button.pack(side="right", padx=(0, 4))
                reset_button.pack(side="right", padx=(0, 4))
                play_button.pack(side="right", padx=(0, 4))
                build_events()
                state["progress"] = 0.0
                state["playing"] = False
                cancel_job()
                update_play_button()
                draw_timeline()
                canvas.after(200, toggle_play)
            else:
                state["playing"] = False
                cancel_job()
                play_button.pack_forget()
                reset_button.pack_forget()
                prev_event_button.pack_forget()
                next_event_button.pack_forget()
                self._draw_attempt_reasons(canvas, play)

        def on_configure(event=None) -> None:
            size = (
                int(getattr(event, "width", 0) or 0),
                int(getattr(event, "height", 0) or 0),
            )
            if size == state["size"]:
                return
            state["size"] = size
            redraw_chart()

        def on_destroy(event=None) -> None:
            state["playing"] = False
            cancel_job()

        play_button.configure(command=toggle_play)
        reset_button.configure(command=reset_timeline)
        prev_event_button.configure(command=lambda: jump_event(-1))
        next_event_button.configure(command=lambda: jump_event(1))
        canvas.bind("<Button-1>", seek)
        canvas.bind("<B1-Motion>", seek)
        canvas.bind("<Configure>", on_configure)
        canvas.bind(
            "<Motion>",
            lambda event: self._on_chart_hover(canvas, event),
        )
        canvas.bind(
            "<Leave>",
            lambda event: canvas.delete("hover_tip"),
        )
        window.bind("<Destroy>", on_destroy, add="+")
        redraw_chart()

        note = (
            "Подробные тайминги и причины доступны только для попыток, "
            "сыгранных с live-трекером. У старых скоров показываются только счётчики."
        )
        tk.Label(
            bottom_bar, text=note, bg=BG, fg=MUTED,
            font=("Segoe UI", 8), anchor="w", justify="left",
        ).pack(fill="x", pady=(6, 4))

        buttons = tk.Frame(bottom_bar, bg=BG)
        buttons.pack(fill="x")
        online_id = int(play.get("online_score_id") or 0)
        ttk.Button(
            buttons, text="Открыть реплей",
            command=lambda: self._open_replay_for_play(play),
        ).pack(side="left")
        ttk.Button(
            buttons, text="Возможный PP",
            command=lambda: self._show_pp_calculator(
                summary,
                initial_mods=int(play.get("mods") or 0),
                initial_play=play,
            ),
        ).pack(side="left", padx=(6, 0))

        def calculate_bpm() -> None:
            self._tempo_cache.pop(str(summary.get("md5") or ""), None)
            bpm_var.set(self._tempo_short_text(summary))
            self._show_bpm_analyzer(
                summary, initial_mods=int(play.get("mods") or 0)
            )

        ttk.Button(
            buttons, text="Посчитать BPM", command=calculate_bpm,
        ).pack(side="left", padx=(6, 0))
        if map_set_id:
            def copy_map_id() -> None:
                self.root.clipboard_clear()
                self.root.clipboard_append(str(map_set_id))
                self._set_status(f"ID карты скопирован: {map_set_id}")

            ttk.Button(
                buttons, text="Скопировать ID",
                command=copy_map_id,
            ).pack(side="left", padx=(6, 0))
            ttk.Button(
                buttons, text="Открыть карту",
                command=lambda: webbrowser.open(
                    f"https://osu.ppy.sh/beatmapsets/{map_set_id}"
                ),
            ).pack(side="left", padx=(6, 0))
        if online_id:
            ttk.Button(
                buttons, text="Страница на osu!",
                command=lambda: webbrowser.open(
                    replay_page_url(online_id, int(play.get("mode") or 0))
                ),
            ).pack(side="left", padx=(6, 0))
        day = str(play.get("day") or "")
        if day:
            ttk.Button(
                buttons, text="Открыть день",
                command=lambda: (
                    window.destroy(),
                    self.notebook.select(self.tab_days),
                    self.days_tree.selection_set(day),
                    self.days_tree.see(day),
                    setattr(self, "selected_day", day),
                    self._load_day_details(day),
                ),
            ).pack(side="left", padx=(6, 0))

        reveal_state: Dict[str, object] = {}
        reveal_button = ttk.Button(
            buttons, text=i18n.tr("Ищу реплей…"), state="disabled",
        )
        reveal_button.pack(side="left", padx=(6, 0))

        def reveal_result() -> None:
            if not window.winfo_exists():
                return
            path = reveal_state.get("path")
            if path is not None:
                reveal_button.configure(
                    text=i18n.tr("Найти в папке"),
                    state="normal",
                    command=lambda p=path: self._reveal_in_explorer(p),
                )
                return
            if reveal_state.get("done"):
                reveal_button.pack_forget()
                return
            window.after(150, reveal_result)

        replays_dir = (
            Path(self.osu_dir) / "Replays" if self.osu_dir else None
        )
        md5_value = str(play.get("md5") or "")
        score_value = int(play.get("score") or 0)
        player_value = str(play.get("player") or "")
        ticks_value = int(play.get("ticks") or 0)

        def find_replay_file() -> None:
            try:
                if (
                    replays_dir is not None
                    and replays_dir.is_dir()
                    and md5_value
                ):
                    info = find_local_replay(
                        replays_dir,
                        md5_value,
                        score_value,
                        player_value,
                        ticks_value,
                        exact_only=True,
                    )
                    if info is not None and info.path.is_file():
                        reveal_state["path"] = info.path
            finally:
                reveal_state["done"] = True

        threading.Thread(target=find_replay_file, daemon=True).start()
        window.after(150, reveal_result)

        ttk.Button(buttons, text="Закрыть", command=window.destroy).pack(side="right")
        self._fit_detail_window(window)

    def _reveal_in_explorer(self, path: Path) -> None:
        try:
            if os.name == "nt":
                subprocess.Popen(["explorer", f"/select,{path}"])
            else:
                subprocess.Popen(["xdg-open", str(Path(path).parent)])
        except OSError as exc:
            messagebox.showerror(
                "Реплей",
                f"{i18n.tr('Не удалось открыть папку:')}\n{exc}",
                parent=self.root,
            )

    def _draw_attempt_reasons(
        self, canvas: tk.Canvas, play: Dict[str, object]
    ) -> None:
        canvas.delete("all")
        width = canvas.winfo_width()
        height = canvas.winfo_height()
        if width < 80 or height < 40:
            return
        entries = [
            ("Промахи", int(play.get("miss") or 0), RED),
            ("Слайдер-\nбрейки",
             int(play.get("slider_breaks") or 0), ORANGE),
            ("Ранние\n100/50", int(play.get("early_hits") or 0), BLUE),
            ("Поздние\n100/50", int(play.get("late_hits") or 0), PURPLE),
        ]
        maximum = max(value for _, value, _ in entries)
        canvas.chart_kind = "count"
        canvas.chart_bars = []
        canvas.chart_bar_boxes = []
        if maximum <= 0:
            canvas.create_text(
                width / 2, height / 2,
                text=i18n.tr(
                    "Нет live-данных: у этой попытки не записаны причины"
                ),
                fill=MUTED, font=("Segoe UI", 9),
            )
            return
        left, right = 22, width - 12
        top, bottom = 16, height - 30
        plot_h = max(1, bottom - top)
        slot = (right - left) / len(entries)
        bar_w = min(72, slot * 0.55)
        canvas.create_line(left, bottom, right, bottom, fill=GRID_SOFT)
        for index, (label, value, color) in enumerate(entries):
            x = left + slot * (index + 0.5)
            bar_h = plot_h * value / maximum
            if value > 0:
                canvas.create_rectangle(
                    x - bar_w / 2, bottom - bar_h,
                    x + bar_w / 2, bottom,
                    fill=color, outline="",
                )
                canvas.create_text(
                    x, bottom - bar_h - 8, text=fmt_int(value),
                    fill=VALUE_TEXT, font=("Segoe UI", 8),
                )
            else:
                canvas.create_line(
                    x - bar_w / 2, bottom, x + bar_w / 2, bottom, fill=TRACK
                )
            canvas.chart_bars.append(
                (i18n.tr(label.replace("\n", " ")), value, x,
                 bottom - bar_h - 10)
            )
            canvas.create_text(
                x, bottom + 15, text=i18n.tr(label),
                fill=MUTED, font=("Segoe UI", 8), justify="center",
            )


    def _startup_dir_prompt(self) -> None:
        try:
            if self.root.state() == "withdrawn":
                self.root.deiconify()
                self.root.update_idletasks()
        except tk.TclError:
            pass
        window = self._detail_window("Папка osu!", 560, 360)
        window.minsize(520, 300)
        window.geometry("560x360")
        self._detail_header(
            window, "Папка osu!",
            "где лежат scores.db и osu!.db — можно найти автоматически",
        )

        body = tk.Frame(window, bg=BG)
        body.pack(fill="both", expand=True, padx=14, pady=12)
        card = tk.Frame(body, bg=CARD, highlightbackground=BORDER, highlightthickness=1)
        card.pack(fill="x")
        inner = tk.Frame(card, bg=CARD)
        inner.pack(fill="x", padx=14, pady=12)

        tk.Label(
            inner, text="Рабочая директория osu!", bg=CARD, fg=TEXT,
            font=("Segoe UI Semibold", 10), anchor="w",
        ).pack(anchor="w")

        initial = self.osu_dir or detect_osu_dir() or ""
        path_var = tk.StringVar(value=initial)
        status_var = tk.StringVar(
            value="Найдена автоматически" if initial else "Не найдена"
        )
        entry_row = tk.Frame(inner, bg=CARD)
        entry_row.pack(fill="x", pady=(7, 0))
        ttk.Entry(entry_row, textvariable=path_var, width=48).pack(
            side="left", fill="x", expand=True
        )

        buttons_row = tk.Frame(inner, bg=CARD)
        buttons_row.pack(fill="x", pady=(7, 0))

        def auto_find() -> None:
            found = detect_osu_dir()
            if found:
                path_var.set(found)
                status_var.set("Найдена автоматически")
            else:
                status_var.set("Автоматически найти не удалось")

        def browse() -> None:
            initial_dir = path_var.get().strip() or str(Path.home())
            chosen = filedialog.askdirectory(
                parent=window,
                title=i18n.tr("Выбери папку osu! (где лежат scores.db и osu!.db)"),
                initialdir=initial_dir,
                mustexist=True,
            )
            if chosen:
                path_var.set(chosen)
                status_var.set("Выбрана вручную")

        ttk.Button(buttons_row, text="Автонайти", command=auto_find).pack(side="left")
        ttk.Button(
            buttons_row, text="Выбрать папку…", command=browse,
        ).pack(side="left", padx=(6, 0))
        tk.Label(
            inner, textvariable=status_var, bg=CARD, fg=MUTED,
            font=("Segoe UI", 8), anchor="w",
        ).pack(anchor="w", pady=(6, 0))

        tk.Label(
            inner,
            text="Это окно появится только при первом запуске. "
                 "Потом папку можно сменить кнопкой «Папка osu!».",
            bg=CARD, fg=MUTED, font=("Segoe UI", 8),
            anchor="w", justify="left", wraplength=500,
        ).pack(anchor="w", pady=(8, 0))

        def save_and_close(use_path: bool) -> None:
            path = path_var.get().strip()
            if use_path:
                if not path or not Path(path).is_dir():
                    messagebox.showerror(
                        "Папка osu!",
                        "Выбери существующую папку с scores.db и osu!.db.",
                        parent=window,
                    )
                    return
                if not is_osu_dir(path):
                    if not messagebox.askyesno(
                        "Это не похоже на osu!",
                        "В выбранной папке нет scores.db или osu!.db.\n\n"
                        f"{path}\n\nВсё равно использовать эту папку?",
                        parent=window,
                    ):
                        return
                self.osu_dir = path
                self.config.osu_dir = path
                self._update_path_label()
            self.config.dir_prompt_done = True
            try:
                save_config(self.config_path, self.config)
            except OSError:
                pass
            window.destroy()

        footer = tk.Frame(body, bg=BG)
        footer.pack(fill="x", pady=(12, 0))
        ttk.Button(
            footer, text="Продолжить",
            command=lambda: save_and_close(True),
        ).pack(side="right")
        ttk.Button(
            footer, text="Позже",
            command=lambda: save_and_close(False),
        ).pack(side="right", padx=(0, 6))

        window.protocol("WM_DELETE_WINDOW", lambda: save_and_close(False))
        window.bind("<Escape>", lambda event: save_and_close(False))
        window.wait_visibility()
        window.grab_set()
        window.wait_window()

    def _choose_dir(self, parent=None) -> None:
        owner = self._dialog_parent(parent)
        if self.osu_dir and is_osu_dir(self.osu_dir):
            initial = self.osu_dir
        else:
            initial = str(Path.home())

        path = filedialog.askdirectory(
            parent=owner,
            title=i18n.tr("Выбери папку osu! (где лежат scores.db и osu!.db)"),
            initialdir=initial,
            mustexist=True,
        )
        if not path:
            return
        if not is_osu_dir(path):
            if not messagebox.askyesno(
                "Это не похоже на osu!",
                "В выбранной папке нет scores.db или osu!.db.\n\n"
                f"{path}\n\nВсё равно использовать эту папку?",
                parent=owner,
            ):
                return

        self.osu_dir = path
        self.config.osu_dir = path
        try:
            save_config(self.config_path, self.config)
        except OSError as exc:
            messagebox.showwarning(
                "Не удалось сохранить настройки",
                f"Папка выбрана, но путь не сохранился:\n{exc}",
                parent=owner,
            )
        self._update_path_label()
        self._set_status("Папка osu! сохранена. Читаю историю…")
        self._start_worker()
        self._stop_live()
        self._start_live()

    def _open_osu_folder(self) -> None:
        path = str(self.osu_dir or "").strip()
        if not path or not Path(path).is_dir():
            self._choose_dir()
            return
        try:
            if os.name == "nt":
                os.startfile(path)
            else:
                subprocess.Popen(["xdg-open", path])
        except OSError as exc:
            messagebox.showerror(
                "Папка osu!",
                f"{i18n.tr('Не удалось открыть папку:')}\n{exc}",
                parent=self.root,
            )

    def _update_path_label(self) -> None:
        label = getattr(self, "path_label", None)
        if label is not None:
            try:
                label.config(text=self.osu_dir or "не выбрана")
            except tk.TclError:
                self.path_label = None
        refresh_cb = getattr(self, "_settings_path_refresh", None)
        if callable(refresh_cb):
            try:
                refresh_cb()
            except tk.TclError:
                self._settings_path_refresh = None

    def _first_run_prompt(self) -> None:
        if self.osu_dir:
            return
        messagebox.showinfo(
            APP_NAME,
            "Не удалось найти папку osu! автоматически.\n\n"
            "Выбери папку, где лежат scores.db и osu!.db.",
            parent=self.root,
        )
        self._choose_dir()

    def _open_settings(self) -> None:
        t0 = time.perf_counter()
        existing = getattr(self, "_settings_window", None)
        if existing is not None:
            try:
                if existing.winfo_exists():
                    existing.lift()
                    existing.focus_force()
                    return
            except tk.TclError:
                pass
            self._settings_window = None

        if self._settings_theme_base is None:
            self._settings_theme_base = self.config.theme

        restore = self._settings_draft
        self._settings_draft = None
        restore_values: Dict[str, object] = {}
        if isinstance(restore, dict) and isinstance(restore.get("values"), dict):
            restore_values = dict(restore["values"])

        saved_state: Dict[str, object] = {
            "theme": str(self._settings_theme_base or self.config.theme or "system"),
            "font_scale": int(self.config.font_scale or 100),
            "background_image": str(self.config.background_image or ""),
            "background_mode": str(self.config.background_mode or "cover"),
            "background_tint": bool(getattr(self.config, "background_tint", True)),
            "language": str(self.config.language or "system"),
            "quality_days": int(self.quality_days),
            "quality_mode": str(self.quality_mode or "days"),
            "chart_style_hit": str(self.chart_styles.get("hit", "line")),
            "chart_style_acc": str(self.chart_styles.get("acc", "line")),
            "chart_style_ur": str(self.chart_styles.get("ur", "line")),
            "month_style_local": str(self.month_styles.get("local", "bar")),
            "month_style_official": str(self.month_styles.get("official", "bar")),
            "target_od": float(self.target_od),
            "player_filter": str(self.player_filter or ""),
            "osu_user": str(self.osu_user or ""),
            "osutrack_enabled": bool(self.config.osutrack_enabled),
            "osu_client_id": str(self.config.osu_client_id or ""),
            "osu_client_secret": str(self.config.osu_client_secret or ""),
            "minimize_to_tray": bool(self.config.minimize_to_tray),
            "interval": int(self.config.interval or 20),
            "backup_interval_hours": int(self.config.backup_interval_hours or 24),
            "backup_keep": int(self.config.backup_keep or 3),
        }
        initial: Dict[str, object] = dict(saved_state)
        initial.update(restore_values)
        initial["theme"] = str(self.config.theme or "system")

        sections_meta = (
            ("appearance", "Внешний вид", "Тема, шрифт, фон и язык"),
            ("charts", "Графики и OD", "Период, стили и аккураси"),
            ("accounts", "Профиль и серверы", "Игрок, Bancho, API"),
            ("tracker", "Трекер и osu!", "Папка, запуск и опрос"),
            ("data", "Данные и бэкапы", "Копии, база, CSV и PP"),
        )
        section_map = {key: (title, sub) for key, title, sub in sections_meta}
        active_section = (
            str(restore.get("section") or "appearance")
            if isinstance(restore, dict)
            else "appearance"
        )
        if active_section not in section_map:
            active_section = "appearance"
        initial_search = (
            str(restore.get("search") or "")
            if isinstance(restore, dict)
            else ""
        )

        scale_pct = max(100, int(self.config.font_scale or 100))
        init_w = min(1040, int(round(840 * scale_pct / 100.0)))
        init_h = min(760, int(round(640 * scale_pct / 100.0)))
        window = self._detail_window("Настройки", init_w, init_h)
        window.minsize(680, 500)
        self._settings_window = window
        self._settings_canvas = None
        self._settings_path_refresh = None

        def persist_config_keeping_theme_base() -> None:
            preview_now = self.config.theme
            if self._settings_theme_base is not None:
                self.config.theme = self._settings_theme_base
            try:
                save_config(self.config_path, self.config)
            except OSError:
                pass
            finally:
                self.config.theme = preview_now

        dark_theme = theme_is_dark(self.config.theme)
        active_accent = PINK if dark_theme else "#b0005a"
        primary_fg = BUTTON_TEXT if _color_is_light(PINK) else "#ffffff"
        light_header = _color_is_light(DARK)
        header_title_fg = TEXT if light_header else "#ffffff"
        header_sub_fg = MUTED if light_header else HEADER_SUBTLE

        header = tk.Frame(window, bg=DARK)
        header.pack(fill="x")
        header_left = tk.Frame(header, bg=DARK)
        header_left.pack(side="left", padx=18, pady=10)
        tk.Label(
            header_left, text="Настройки", bg=DARK, fg=header_title_fg,
            font=("Segoe UI Semibold", 13), anchor="w", justify="left",
        ).pack(anchor="w")
        header_sub_label = tk.Label(
            header_left, text="", bg=DARK, fg=header_sub_fg,
            font=("Segoe UI", 8), anchor="w", justify="left",
        )
        header_sub_label.pack(anchor="w")

        toast_label = tk.Label(
            header, text="", bg=DARK_SOFT, fg=header_title_fg,
            font=("Segoe UI Semibold", 8), padx=10, pady=4,
        )
        toast_job: List[Optional[str]] = [None]

        def show_toast(text: str, error: bool = False, duration: int = 3200) -> None:
            if toast_job[0] is not None:
                try:
                    window.after_cancel(toast_job[0])
                except tk.TclError:
                    pass
                toast_job[0] = None
            try:
                bg_color = ERROR if error else (SELECT_BG if light_header else DARK_SOFT)
                fg_color = "#ffffff" if error else (TEXT if light_header else "#ffffff")
                toast_label.configure(
                    text=i18n.tr(text), bg=bg_color, fg=fg_color
                )
                if not toast_label.winfo_manager():
                    toast_label.pack(side="right", padx=18, pady=10)
                toast_job[0] = window.after(
                    duration,
                    lambda: (
                        toast_label.pack_forget()
                        if toast_label.winfo_exists()
                        else None
                    ),
                )
            except tk.TclError:
                pass

        if light_header:
            tk.Frame(window, bg=BORDER, height=1).pack(fill="x")

        footer_wrap = tk.Frame(window, bg=CARD)
        footer_wrap.pack(side="bottom", fill="x")
        tk.Frame(footer_wrap, bg=BORDER, height=1).pack(fill="x")
        footer = tk.Frame(footer_wrap, bg=CARD)
        footer.pack(fill="x", padx=14, pady=9)

        reset_section_btn = ttk.Button(
            footer, text="Сбросить раздел", width=16,
        )
        reset_section_btn.pack(side="left")

        dirty_label = tk.Label(
            footer, text="", bg=CARD, fg=MUTED,
            font=("Segoe UI", 8), anchor="w",
        )
        dirty_label.pack(side="left", padx=(12, 0))

        save_btn = tk.Button(
            footer, text="Сохранить",
            bg=PINK, fg=primary_fg,
            activebackground="#ff7fb8", activeforeground=primary_fg,
            bd=0, highlightthickness=0, relief="flat",
            cursor="hand2", takefocus=0,
            font=("Segoe UI Semibold", 9), padx=16, pady=5,
        )
        save_btn.pack(side="right")

        apply_btn = ttk.Button(footer, text="Применить")
        apply_btn.pack(side="right", padx=(0, 6))

        cancel_btn = ttk.Button(footer, text="Отмена")
        cancel_btn.pack(side="right", padx=(0, 6))

        main = tk.Frame(window, bg=BG)
        main.pack(fill="both", expand=True)

        sidebar = tk.Frame(main, bg=CARD, width=216)
        sidebar.pack(side="left", fill="y")
        sidebar.pack_propagate(False)
        tk.Label(
            sidebar,
            text=f"{APP_NAME} v{APP_VERSION}",
            bg=CARD,
            fg=MUTED,
            font=("Segoe UI", 8),
            anchor="w",
        ).pack(side="bottom", fill="x", padx=12, pady=(4, 10))
        tk.Frame(main, bg=BORDER, width=1).pack(side="left", fill="y")

        search_outer = tk.Frame(sidebar, bg=CARD)
        search_outer.pack(fill="x", padx=10, pady=(10, 8))
        search_box = tk.Frame(
            search_outer, bg=ROW_GROUP,
            highlightbackground=BORDER, highlightthickness=1,
        )
        search_box.pack(fill="x")
        tk.Label(
            search_box, text="⌕", bg=ROW_GROUP, fg=MUTED,
            font=("Segoe UI", 10), padx=6,
        ).pack(side="left")
        search_entry = tk.Entry(
            search_box, bg=ROW_GROUP, fg=TEXT, insertbackground=TEXT,
            bd=0, highlightthickness=0, font=("Segoe UI", 9),
        )
        search_entry.pack(side="left", fill="x", expand=True, pady=5)
        search_placeholder = tk.Label(
            search_entry, text="Поиск настроек…", bg=ROW_GROUP, fg=MUTED,
            font=("Segoe UI", 8), anchor="w", cursor="xterm",
        )
        search_clear_btn = tk.Button(
            search_box, text="×", bg=ROW_GROUP, fg=MUTED,
            activebackground=ROW_GROUP, activeforeground=TEXT,
            bd=0, highlightthickness=0, relief="flat", cursor="hand2",
            takefocus=0, font=("Segoe UI", 10), padx=6,
        )

        nav_frame = tk.Frame(sidebar, bg=CARD)
        nav_frame.pack(fill="x", padx=6, pady=(2, 0))
        nav_widgets: Dict[str, Dict[str, tk.Widget]] = {}

        sidebar_bottom = tk.Frame(sidebar, bg=CARD)
        sidebar_bottom.pack(side="bottom", fill="x", padx=12, pady=(8, 10))
        tk.Frame(sidebar_bottom, bg=BORDER, height=1).pack(
            fill="x", pady=(0, 8)
        )
        tk.Label(
            sidebar_bottom,
            text="Ctrl+S — сохранить\nCtrl+F — поиск · Ctrl+1–5 — разделы",
            bg=CARD, fg=MUTED, font=("Segoe UI", 8),
            anchor="w", justify="left",
        ).pack(anchor="w")

        content_wrap = tk.Frame(main, bg=BG)
        content_wrap.pack(side="left", fill="both", expand=True)
        canvas = tk.Canvas(content_wrap, bg=BG, highlightthickness=0, bd=0)
        scroll = ttk.Scrollbar(
            content_wrap, orient="vertical", command=canvas.yview
        )
        scroll.pack(side="right", fill="y")
        canvas.pack(side="left", fill="both", expand=True)
        canvas.configure(yscrollcommand=scroll.set)
        self._settings_canvas = canvas

        body = tk.Frame(canvas, bg=BG)
        body_id = canvas.create_window((0, 0), window=body, anchor="nw")
        cards_host = tk.Frame(body, bg=BG)
        cards_host.pack(fill="x", padx=14, pady=(12, 14))

        wrap_labels: List[Tuple[tk.Label, int]] = []
        last_wrap_width = [0]

        def add_hint(
            parent: tk.Widget, text: str, offset: int = 44,
            bg: Optional[str] = None, fg: Optional[str] = None,
            font=("Segoe UI", 8),
        ) -> tk.Label:
            lbl = tk.Label(
                parent, text=text,
                bg=CARD if bg is None else bg,
                fg=MUTED if fg is None else fg,
                font=font, anchor="w", justify="left", wraplength=500,
            )
            wrap_labels.append((lbl, offset))
            return lbl

        def sync_scroll(_event=None) -> None:
            try:
                width = max(1, canvas.winfo_width())
                canvas.itemconfigure(body_id, width=width)
                if width > 60 and abs(width - last_wrap_width[0]) >= 6:
                    last_wrap_width[0] = width
                    inner_w = max(240, width - 28)
                    alive_labels: List[Tuple[tk.Label, int]] = []
                    for lbl, offset in wrap_labels:
                        try:
                            if lbl.winfo_exists():
                                lbl.configure(
                                    wraplength=max(180, inner_w - offset)
                                )
                                alive_labels.append((lbl, offset))
                        except tk.TclError:
                            pass
                    wrap_labels[:] = alive_labels
                canvas.configure(scrollregion=canvas.bbox("all"))
            except tk.TclError:
                pass

        body.bind("<Configure>", sync_scroll)
        canvas.bind("<Configure>", sync_scroll)

        def scroll_canvas(event) -> str:
            try:
                first, last = canvas.yview()
                if first <= 0.0 and last >= 1.0:
                    return "break"
                canvas.yview_scroll(-1 if event.delta > 0 else 1, "units")
            except tk.TclError:
                pass
            return "break"

        window.bind("<MouseWheel>", scroll_canvas)

        cards_registry: List[Dict[str, object]] = []
        empty_search_card = tk.Frame(
            cards_host, bg=CARD, highlightbackground=BORDER,
            highlightthickness=1,
        )
        empty_inner = tk.Frame(empty_search_card, bg=CARD)
        empty_inner.pack(fill="x", padx=18, pady=24)
        empty_title_lbl = tk.Label(
            empty_inner, text="Ничего не найдено", bg=CARD, fg=TEXT,
            font=("Segoe UI Semibold", 10),
        )
        empty_title_lbl.pack()
        empty_sub_lbl = tk.Label(
            empty_inner,
            text="Попробуй другое слово или сбрось поиск.",
            bg=CARD, fg=MUTED, font=("Segoe UI", 8),
        )
        empty_sub_lbl.pack(pady=(3, 10))
        ttk.Button(
            empty_inner, text="Сбросить поиск",
            command=lambda: clear_search(),
        ).pack()

        def make_card(
            section: str,
            title: str,
            subtitle: str = "",
            keywords: str = "",
        ) -> Tuple[tk.Frame, tk.Frame, tk.Frame]:
            card = tk.Frame(
                cards_host, bg=CARD, highlightbackground=BORDER,
                highlightthickness=1,
            )
            inner = tk.Frame(card, bg=CARD)
            inner.pack(fill="x", padx=14, pady=12)

            head = tk.Frame(inner, bg=CARD)
            head.pack(fill="x")
            title_box = tk.Frame(head, bg=CARD)
            title_box.pack(side="left", fill="x", expand=True)
            tk.Label(
                title_box, text=title, bg=CARD, fg=TEXT,
                font=("Segoe UI Semibold", 10), anchor="w",
            ).pack(side="left")
            if subtitle:
                tk.Label(
                    title_box, text=subtitle, bg=CARD, fg=MUTED,
                    font=("Segoe UI", 8), anchor="w",
                ).pack(side="left", padx=(8, 0))

            head_right = tk.Frame(head, bg=CARD)
            head_right.pack(side="right")

            sec_title = section_map[section][0]
            badge = tk.Label(
                head_right, text=sec_title, bg=ROW_GROUP, fg=MUTED,
                font=("Segoe UI", 8), padx=7, pady=2, cursor="hand2",
                highlightthickness=1, highlightbackground=BORDER,
            )
            badge.bind(
                "<Button-1>",
                lambda _e, s=section: (clear_search(switch_to=s)),
            )

            search_blob = " ".join([
                title, i18n.tr(title),
                subtitle, i18n.tr(subtitle),
                sec_title, i18n.tr(sec_title),
                keywords,
            ]).casefold()
            cards_registry.append({
                "section": section,
                "card": card,
                "badge": badge,
                "search": search_blob,
            })
            return card, inner, head_right

        def make_segmented(
            parent: tk.Widget,
            variable: tk.StringVar,
            options: Sequence[Tuple[str, str]],
            on_change=None,
            bg_idle: Optional[str] = None,
            padx: int = 10,
        ) -> Tuple[tk.Frame, object]:
            idle_bg = ROW_GROUP if bg_idle is None else bg_idle
            outer = tk.Frame(parent, bg=BORDER, padx=1, pady=1)
            buttons: List[Tuple[str, tk.Label]] = []
            enabled_state = [True]

            def paint(*_args) -> None:
                cur = str(variable.get())
                is_en = enabled_state[0]
                for key, lbl in buttons:
                    selected = key == cur
                    try:
                        if not is_en:
                            lbl.configure(
                                bg=idle_bg, fg=MUTED,
                                font=("Segoe UI", 8), cursor="",
                            )
                        elif selected:
                            lbl.configure(
                                bg=SELECT_BG, fg=TEXT,
                                font=("Segoe UI Semibold", 8), cursor="hand2",
                            )
                        else:
                            lbl.configure(
                                bg=idle_bg, fg=MUTED,
                                font=("Segoe UI", 8), cursor="hand2",
                            )
                    except tk.TclError:
                        pass

            def select_key(key: str) -> None:
                if not enabled_state[0]:
                    return
                if str(variable.get()) != key:
                    variable.set(key)
                    if callable(on_change):
                        on_change()
                paint()

            for idx, (key, label) in enumerate(options):
                if idx > 0:
                    tk.Frame(outer, bg=BORDER, width=1).pack(
                        side="left", fill="y"
                    )
                btn = tk.Label(
                    outer, text=label, bg=idle_bg, fg=MUTED,
                    font=("Segoe UI", 8), padx=padx, pady=4, cursor="hand2",
                )
                btn.pack(side="left")
                btn.bind("<Button-1>", lambda _e, k=key: select_key(k))
                btn.bind(
                    "<Enter>",
                    lambda _e, k=key, w=btn: (
                        w.configure(bg=CARD, fg=TEXT)
                        if enabled_state[0] and str(variable.get()) != k
                        else None
                    ),
                )
                btn.bind("<Leave>", lambda _e: paint())
                buttons.append((key, btn))

            variable.trace_add("write", paint)
            paint()

            def set_enabled(flag: bool) -> None:
                enabled_state[0] = bool(flag)
                paint()

            return outer, set_enabled

        def make_presets(
            parent: tk.Widget,
            variable: tk.StringVar,
            presets: Sequence[Tuple[str, str]],
            numeric: bool = True,
            on_pick=None,
            bg_parent: Optional[str] = None,
        ) -> Tuple[tk.Frame, object]:
            host_bg = CARD if bg_parent is None else bg_parent
            row = tk.Frame(parent, bg=host_bg)
            chips: List[Tuple[str, tk.Label]] = []
            enabled_state = [True]

            def matches(raw: str, target: str) -> bool:
                if numeric:
                    try:
                        a = float(raw.replace(",", ".").replace("%", "").strip())
                        b = float(target.replace(",", ".").strip())
                        return abs(a - b) < 1e-6
                    except ValueError:
                        return False
                return raw.strip() == target.strip()

            def paint(*_args) -> None:
                cur = str(variable.get())
                is_en = enabled_state[0]
                for val, chip in chips:
                    active = is_en and matches(cur, val)
                    try:
                        if not is_en:
                            chip.configure(
                                bg=ROW_GROUP, fg=MUTED,
                                highlightbackground=BORDER,
                                font=("Segoe UI", 8), cursor="",
                            )
                        elif active:
                            chip.configure(
                                bg=SELECT_BG, fg=TEXT,
                                highlightbackground=PINK,
                                font=("Segoe UI Semibold", 8), cursor="hand2",
                            )
                        else:
                            chip.configure(
                                bg=ROW_GROUP, fg=MUTED,
                                highlightbackground=BORDER,
                                font=("Segoe UI", 8), cursor="hand2",
                            )
                    except tk.TclError:
                        pass

            def pick(val: str) -> None:
                if not enabled_state[0]:
                    return
                variable.set(val)
                if callable(on_pick):
                    on_pick()
                paint()

            for idx, (val, label) in enumerate(presets):
                chip = tk.Label(
                    row, text=label, bg=ROW_GROUP, fg=MUTED,
                    font=("Segoe UI", 8), padx=7, pady=2,
                    highlightthickness=1, highlightbackground=BORDER,
                    cursor="hand2",
                )
                chip.pack(side="left", padx=(0 if idx == 0 else 4, 0))
                chip.bind("<Button-1>", lambda _e, v=val: pick(v))
                chip.bind(
                    "<Enter>",
                    lambda _e, v=val, w=chip: (
                        w.configure(bg=CARD, fg=TEXT)
                        if enabled_state[0]
                        and not matches(str(variable.get()), v)
                        else None
                    ),
                )
                chip.bind("<Leave>", lambda _e: paint())
                chips.append((val, chip))

            variable.trace_add("write", paint)
            paint()

            def set_enabled(flag: bool) -> None:
                enabled_state[0] = bool(flag)
                paint()

            return row, set_enabled

        theme_var = tk.StringVar(value=str(initial["theme"]))

        _, theme_inner, theme_head_right = make_card(
            "appearance",
            "Тема оформления",
            "предпросмотр сразу",
            keywords="theme палитра palette цвет color тёмная светлая dark light "
                     "системная system sakura nord gruvbox midnight amoled",
        )
        theme_links = tk.Frame(theme_head_right, bg=CARD)
        theme_links.pack(side="left", padx=(0, 6))
        tk.Button(
            theme_links, text="Папка тем", command=self._open_themes_dir,
            bg=CARD, fg=MUTED, activebackground=ROW_GROUP,
            activeforeground=TEXT, bd=0, highlightthickness=0, relief="flat",
            cursor="hand2", takefocus=0, font=("Segoe UI", 8), padx=6, pady=2,
        ).pack(side="left")

        theme_grid = tk.Frame(theme_inner, bg=CARD)
        theme_grid.pack(fill="x", pady=(10, 0))

        def draw_theme_swatch(cv: tk.Canvas, tid: str) -> None:
            try:
                w = max(64, int(cv.winfo_width()))
                h = max(24, int(cv.winfo_height()))
                cv.delete("all")
                if tid == "system":
                    mid = w // 2
                    for side_idx, pal in enumerate((LIGHT_PALETTE, DARK_PALETTE)):
                        x0 = 0 if side_idx == 0 else mid
                        x1 = mid if side_idx == 0 else w
                        cv.create_rectangle(x0, 0, x1, h, fill=pal["BG"], outline="")
                        cv.create_rectangle(x0, 0, x1, 8, fill=pal["DARK"], outline="")
                        cv.create_rectangle(
                            x0 + 4, 11, x1 - 4, h - 4,
                            fill=pal["CARD"], outline=pal["BORDER"],
                        )
                        cv.create_rectangle(
                            x0 + 7, 15, max(x0 + 12, x1 - 8), 18,
                            fill=pal["PINK"] if side_idx == 0 else pal["TEXT"],
                            outline="",
                        )
                    cv.create_line(mid, 0, mid, h, fill=BORDER)
                    return

                pal = THEMES.get(tid, LIGHT_PALETTE)
                cv.create_rectangle(0, 0, w, h, fill=pal["BG"], outline="")
                cv.create_rectangle(0, 0, w, 9, fill=pal["DARK"], outline="")
                cv.create_oval(5, 2, 10, 7, fill=pal["PINK"], outline="")
                cv.create_rectangle(
                    5, 12, w - 5, h - 4,
                    fill=pal["CARD"], outline=pal["BORDER"],
                )
                cv.create_rectangle(
                    9, 16, max(18, int(w * 0.55)), 19,
                    fill=pal["TEXT"], outline="",
                )
                cv.create_rectangle(
                    w - 22, 15, w - 9, 20,
                    fill=pal["PINK"], outline="",
                )
            except tk.TclError:
                pass

        def build_theme_grid() -> None:
            for child in theme_grid.winfo_children():
                child.destroy()
            options: List[Tuple[str, str]] = [
                ("system", "Системная"),
                ("light", "Светлая"),
                ("dark", "Тёмная"),
            ]
            for tid in sorted(
                CUSTOM_THEMES,
                key=lambda key: str(
                    CUSTOM_THEMES[key].get("name") or key
                ).casefold(),
            ):
                options.append(
                    (tid, str(CUSTOM_THEMES[tid].get("name") or tid))
                )
            cols = 4
            for col in range(cols):
                theme_grid.columnconfigure(col, weight=1, uniform="themeswatch")
            cur_theme = str(theme_var.get())
            for idx, (tid, label) in enumerate(options):
                r, c = divmod(idx, cols)
                selected = tid == cur_theme
                tile_bg = SELECT_BG if selected else ROW_GROUP
                tile = tk.Frame(
                    theme_grid, bg=tile_bg,
                    highlightbackground=PINK if selected else BORDER,
                    highlightthickness=2 if selected else 1,
                    cursor="hand2",
                )
                tile.grid(
                    row=r, column=c, sticky="nsew",
                    padx=(0 if c == 0 else 6, 0),
                    pady=(0 if r == 0 else 6, 0),
                )
                swatch = tk.Canvas(
                    tile, height=28, bg=tile_bg,
                    highlightthickness=0, bd=0, cursor="hand2",
                )
                swatch.pack(fill="x", padx=5, pady=(5, 3))
                swatch.bind(
                    "<Configure>",
                    lambda _e, cv=swatch, t=tid: draw_theme_swatch(cv, t),
                )
                name_row = tk.Frame(tile, bg=tile_bg)
                name_row.pack(fill="x", padx=6, pady=(0, 5))
                if selected:
                    dot = tk.Label(
                        name_row, text="●", bg=tile_bg, fg=active_accent,
                        font=("Segoe UI", 7), cursor="hand2",
                    )
                    dot.pack(side="left", padx=(0, 3))
                name_lbl = tk.Label(
                    name_row, text=label, bg=tile_bg,
                    fg=TEXT if selected else MUTED,
                    font=("Segoe UI Semibold", 8) if selected else ("Segoe UI", 8),
                    anchor="w", cursor="hand2",
                )
                name_lbl.pack(side="left", fill="x", expand=True)

                def on_pick(_e=None, t=tid) -> None:
                    if t != str(theme_var.get()):
                        theme_var.set(t)
                        self._preview_settings_theme(t, capture_draft(theme_override=t))

                targets = [tile, swatch, name_row, name_lbl]
                if selected:
                    targets.append(dot)
                for w in targets:
                    w.bind("<Button-1>", on_pick)
                if not selected:
                    def on_enter(_e, f=tile, lbl=name_lbl) -> None:
                        try:
                            f.configure(highlightbackground=PINK)
                            lbl.configure(fg=TEXT)
                        except tk.TclError:
                            pass

                    def on_leave(_e, f=tile, lbl=name_lbl) -> None:
                        try:
                            f.configure(highlightbackground=BORDER)
                            lbl.configure(fg=MUTED)
                        except tk.TclError:
                            pass

                    for w in targets:
                        w.bind("<Enter>", on_enter)
                        w.bind("<Leave>", on_leave)

        def reload_themes_list() -> None:
            load_custom_themes()
            build_theme_grid()
            show_toast("Список тем обновлён")

        tk.Button(
            theme_links, text="Обновить", command=reload_themes_list,
            bg=CARD, fg=MUTED, activebackground=ROW_GROUP,
            activeforeground=TEXT, bd=0, highlightthickness=0, relief="flat",
            cursor="hand2", takefocus=0, font=("Segoe UI", 8), padx=6, pady=2,
        ).pack(side="left")

        build_theme_grid()
        add_hint(
            theme_inner,
            "Свои темы можно положить в папку themes в формате JSON. "
            "При «Отмена» вернётся прежняя тема.",
        ).pack(anchor="w", pady=(8, 0))

        _, font_inner, _ = make_card(
            "appearance",
            "Размер текста",
            "80–160%",
            keywords="размер текста шрифт масштаб font scale size zoom проценты",
        )
        font_scale_var = tk.StringVar(value=str(int(initial["font_scale"])))
        font_ctrl = tk.Frame(font_inner, bg=CARD)
        font_ctrl.pack(fill="x", pady=(8, 0))
        tk.Label(
            font_ctrl, text="Масштаб:", bg=CARD, fg=MUTED,
            font=("Segoe UI", 8),
        ).pack(side="left")
        ttk.Spinbox(
            font_ctrl, from_=80, to=160, increment=5, width=6,
            textvariable=font_scale_var,
        ).pack(side="left", padx=(8, 0))
        tk.Label(
            font_ctrl, text="%", bg=CARD, fg=MUTED,
            font=("Segoe UI", 8),
        ).pack(side="left", padx=(4, 10))
        font_presets_row, _ = make_presets(
            font_ctrl, font_scale_var,
            [("85", "85%"), ("100", "100%"), ("115", "115%"),
             ("130", "130%"), ("150", "150%")],
            numeric=True,
        )
        font_presets_row.pack(side="right")

        font_preview_box = tk.Frame(
            font_inner, bg=ROW_GROUP, highlightbackground=BORDER,
            highlightthickness=1,
        )
        font_preview_box.pack(fill="x", pady=(8, 0))
        font_preview_lbl = tk.Label(
            font_preview_box,
            text=f"Пример текста · {APP_NAME} · 98.42% · 245 PP",
            bg=ROW_GROUP, fg=TEXT, font=("Segoe UI", 9),
            anchor="w", padx=10, pady=7,
        )
        font_preview_lbl.pack(fill="x")

        def update_font_preview(*_args) -> None:
            try:
                val = max(
                    80, min(160, int(font_scale_var.get().replace("%", "").strip()))
                )
            except ValueError:
                return
            cur_scale = max(80, int(self.config.font_scale or 100))
            pt = max(7, min(16, int(round(9.0 * val / cur_scale))))
            try:
                font_preview_lbl.configure(font=("Segoe UI", pt))
            except tk.TclError:
                pass

        font_scale_var.trace_add("write", update_font_preview)
        update_font_preview()

        _, bg_card_inner, _ = make_card(
            "appearance",
            "Фон программы",
            "своё изображение",
            keywords="фон картинка изображение обои background image wallpaper "
                     "режим оттенок tint позиция масштаб cover contain stretch",
        )
        background_var = tk.StringVar(value=str(initial["background_image"]))
        background_mode_var = tk.StringVar(
            value=str(initial["background_mode"] or "cover")
        )
        tint_var = tk.BooleanVar(value=bool(initial["background_tint"]))

        def background_display(path: str) -> str:
            if not path:
                return i18n.tr("не выбрано")
            name = Path(path).name
            if len(name) > 38:
                name = name[:36].rstrip() + "…"
            return name

        bg_panel = tk.Frame(
            bg_card_inner, bg=ROW_GROUP, highlightbackground=BORDER,
            highlightthickness=1,
        )
        bg_panel.pack(fill="x", pady=(8, 0))
        bg_panel_inner = tk.Frame(bg_panel, bg=ROW_GROUP)
        bg_panel_inner.pack(fill="x", padx=10, pady=9)
        preview_width, preview_height = 144, 62
        preview_canvas = tk.Canvas(
            bg_panel_inner, width=preview_width, height=preview_height,
            bg=CARD, highlightthickness=1, highlightbackground=BORDER,
            bd=0, cursor="hand2",
        )
        preview_canvas.pack(side="left")
        bg_text = tk.Frame(bg_panel_inner, bg=ROW_GROUP)
        bg_text.pack(side="left", fill="x", expand=True, padx=(12, 0))
        background_label = tk.Label(
            bg_text, text=background_display(background_var.get()),
            bg=ROW_GROUP, fg=TEXT, font=("Segoe UI Semibold", 9),
            anchor="w",
        )
        background_label.pack(anchor="w")
        bg_mode_note = tk.Label(
            bg_text, text="", bg=ROW_GROUP, fg=MUTED,
            font=("Segoe UI", 8), anchor="w", justify="left", wraplength=320,
        )
        bg_mode_note.pack(anchor="w", pady=(1, 6))
        wrap_labels.append((bg_mode_note, 230))
        background_buttons = tk.Frame(bg_text, bg=ROW_GROUP)
        background_buttons.pack(anchor="w")
        self._bg_preview_photo = None

        def update_bg_preview(path: str) -> None:
            preview_canvas.delete("all")
            self._bg_preview_photo = None
            if path:
                try:
                    from PIL import Image, ImageOps, ImageTk
                    image = Image.open(path).convert("RGB")
                    fitted = ImageOps.fit(
                        image, (preview_width, preview_height),
                        Image.LANCZOS,
                    )
                    photo = ImageTk.PhotoImage(fitted)
                    self._bg_preview_photo = photo
                    preview_canvas.create_image(
                        0, 0, image=photo, anchor="nw",
                    )
                    return
                except Exception:
                    pass
            preview_canvas.create_text(
                preview_width // 2, preview_height // 2,
                text=i18n.tr("нет фото"), fill=MUTED,
                font=("Segoe UI", 8),
            )

        def choose_background() -> None:
            path = filedialog.askopenfilename(
                parent=window,
                title=i18n.tr("Фон программы"),
                filetypes=[
                    (
                        i18n.tr("Изображения"),
                        "*.png *.jpg *.jpeg *.bmp *.webp",
                    ),
                    (i18n.tr("Все файлы"), "*.*"),
                ],
            )
            if path:
                background_var.set(path)
                update_bg_preview(path)
                update_bg_actions()

        def reset_background() -> None:
            background_var.set("")
            update_bg_preview("")
            update_bg_actions()

        def open_bg_editor() -> None:
            chosen = background_var.get().strip()
            if not chosen:
                return
            chosen_mode = str(background_mode_var.get() or "cover")
            if chosen_mode != "cover":
                chosen_mode = "cover"
                background_mode_var.set("cover")
            chosen_tint = bool(tint_var.get())
            draft_now = capture_draft()
            self._settings_draft = draft_now
            self._settings_return_after_bg = True

            old_had_bg = bool(self.config.background_image)
            bg_file_changed = chosen != self.config.background_image
            mode_changed = chosen_mode != self.config.background_mode
            tint_changed_now = chosen_tint != bool(
                getattr(self.config, "background_tint", True)
            )
            self.config.background_image = chosen
            self.config.data["background_image"] = chosen
            self.config.background_mode = chosen_mode
            self.config.data["background_mode"] = chosen_mode
            self.config.background_tint = chosen_tint
            self.config.data["background_tint"] = chosen_tint
            if bg_file_changed or mode_changed or tint_changed_now:
                persist_config_keeping_theme_base()
            self._settings_window = None
            self._settings_canvas = None
            self._settings_path_refresh = None
            try:
                window.destroy()
            except tk.TclError:
                pass
            if bool(chosen) != old_had_bg:
                self._rebuild_ui()
                self.root.after(120, self._open_background_editor)
            else:
                if bg_file_changed or mode_changed or tint_changed_now:
                    self._refresh_app_background()
                self.root.after(60, self._open_background_editor)

        preview_canvas.bind("<Button-1>", lambda _e: choose_background())
        ttk.Button(
            background_buttons, text="Выбрать…", command=choose_background,
            width=12,
        ).pack(side="left")
        bg_edit_button = ttk.Button(
            background_buttons, text="Настроить…", command=open_bg_editor,
            width=12,
        )
        bg_edit_button.pack(side="left", padx=(6, 0))
        bg_remove_button = ttk.Button(
            background_buttons, text="Убрать", command=reset_background,
            width=9,
        )
        bg_remove_button.pack(side="left", padx=(6, 0))

        bg_mode_row = tk.Frame(bg_card_inner, bg=CARD)
        bg_mode_row.pack(fill="x", pady=(10, 0))
        tk.Label(
            bg_mode_row, text="Режим фона:", bg=CARD, fg=MUTED,
            font=("Segoe UI", 8), anchor="w",
        ).pack(anchor="w", pady=(0, 4))
        bg_mode_seg, set_bg_mode_enabled = make_segmented(
            bg_mode_row,
            background_mode_var,
            [
                ("cover", "Заполнить"),
                ("contain", "Вписать"),
                ("stretch", "Растянуть"),
                ("center", "По центру"),
                ("tile", "Мозаика"),
            ],
            on_change=lambda: update_bg_actions(),
            padx=8,
        )
        bg_mode_seg.pack(anchor="w")

        tint_check = ttk.Checkbutton(
            bg_card_inner,
            text="Накладывать оттенок темы на фон",
            variable=tint_var,
        )
        tint_check.pack(anchor="w", pady=(8, 0))

        def update_bg_actions(*_args) -> None:
            path = background_var.get().strip()
            has_file = bool(path)
            is_cover = str(background_mode_var.get() or "cover") == "cover"
            try:
                background_label.configure(
                    text=background_display(path),
                    fg=TEXT if has_file else MUTED,
                )
                bg_remove_button.configure(
                    state="normal" if has_file else "disabled"
                )
                bg_edit_button.configure(
                    state="normal" if (has_file and is_cover) else "disabled"
                )
                tint_check.configure(
                    state="normal" if has_file else "disabled"
                )
                if not has_file:
                    bg_mode_note.configure(
                        text="Кликни по превью или «Выбрать…»"
                    )
                elif not is_cover:
                    bg_mode_note.configure(
                        text="Позиция и масштаб доступны в режиме «Заполнить»"
                    )
                else:
                    bg_mode_note.configure(
                        text="Нажми «Настроить…», чтобы задать позицию и масштаб"
                    )
            except tk.TclError:
                pass
            set_bg_mode_enabled(has_file)

        background_var.trace_add("write", update_bg_actions)
        background_mode_var.trace_add("write", update_bg_actions)
        update_bg_preview(background_var.get())
        update_bg_actions()

        add_hint(
            bg_card_inner,
            "Шапку профиля можно двигать мышью прямо на вкладке «Сводка».",
        ).pack(anchor="w", pady=(6, 0))

        _, lang_inner, _ = make_card(
            "appearance",
            "Язык и переводы",
            "интерфейс программы",
            keywords="язык перевод локализация language translation i18n json "
                     "русский english",
        )
        known_lang_names = {
            "system": "Системный",
            "ru": "Русский (ru)",
            "en": "English (en)",
        }
        language_codes = [
            code for code in (i18n.available_languages() or ["en"])
            if code != "system"
        ]
        cur_lang_code = str(initial["language"] or "system")
        if cur_lang_code != "system" and cur_lang_code not in language_codes:
            language_codes.append(cur_lang_code)
        language_codes.insert(0, "system")

        lang_code_to_label: Dict[str, str] = {}
        lang_label_to_code: Dict[str, str] = {}
        lang_display_values: List[str] = []
        for code in language_codes:
            raw_lbl = known_lang_names.get(code, f"{code.upper()} ({code})")
            tr_lbl = i18n.tr(raw_lbl)
            lang_code_to_label[code] = tr_lbl
            lang_label_to_code[raw_lbl] = code
            lang_label_to_code[tr_lbl] = code
            lang_label_to_code[code] = code
            lang_display_values.append(raw_lbl)

        language_var = tk.StringVar(
            value=lang_code_to_label.get(cur_lang_code, i18n.tr("Системный"))
        )
        lang_row = tk.Frame(lang_inner, bg=CARD)
        lang_row.pack(fill="x", pady=(8, 0))
        tk.Label(
            lang_row, text="Язык интерфейса:", bg=CARD, fg=MUTED,
            font=("Segoe UI", 8),
        ).pack(side="left")
        ttk.Combobox(
            lang_row, textvariable=language_var,
            values=lang_display_values, state="readonly", width=18,
        ).pack(side="left", padx=(8, 0))
        ttk.Button(
            lang_row, text="JSON переводов",
            command=self._open_translation_file,
        ).pack(side="right")

        _, period_card_inner, _ = make_card(
            "charts",
            "Период графиков качества",
            "окно расчёта",
            keywords="графики период дни месяц quality period days month последние",
        )
        quality_mode_var = tk.StringVar(
            value="month" if str(initial["quality_mode"]) == "month" else "days"
        )
        period_var = tk.StringVar(value=str(int(initial["quality_days"])))

        mode_row = tk.Frame(period_card_inner, bg=CARD)
        mode_row.pack(fill="x", pady=(8, 0))
        tk.Label(
            mode_row, text="Режим:", bg=CARD, fg=MUTED,
            font=("Segoe UI", 8),
        ).pack(side="left")
        qmode_seg, _ = make_segmented(
            mode_row, quality_mode_var,
            [("days", "Последние N дней"), ("month", "Текущий месяц")],
        )
        qmode_seg.pack(side="right")

        days_row = tk.Frame(period_card_inner, bg=CARD)
        days_row.pack(fill="x", pady=(10, 0))
        tk.Label(
            days_row, text="Период:", bg=CARD, fg=MUTED,
            font=("Segoe UI", 8),
        ).pack(side="left")
        period_spin = ttk.Spinbox(
            days_row, textvariable=period_var, from_=1, to=3650, width=7,
        )
        period_spin.pack(side="left", padx=(8, 0))
        tk.Label(
            days_row, text="игровых дней", bg=CARD, fg=MUTED,
            font=("Segoe UI", 8),
        ).pack(side="left", padx=(5, 0))

        period_presets_row, set_period_presets_enabled = make_presets(
            period_card_inner, period_var,
            [("7", "7 д"), ("14", "14 д"), ("30", "30 д"),
             ("90", "90 д"), ("180", "180 д"), ("365", "365 д")],
            numeric=True,
        )
        period_presets_row.pack(anchor="w", pady=(8, 0))

        def update_period_state(*_args) -> None:
            is_days = str(quality_mode_var.get()) != "month"
            try:
                period_spin.configure(state="normal" if is_days else "disabled")
            except tk.TclError:
                pass
            set_period_presets_enabled(is_days)

        quality_mode_var.trace_add("write", update_period_state)
        update_period_state()

        add_hint(
            period_card_inner,
            "«Текущий месяц» — с 1-го числа по сегодня. "
            "«Последние N дней» — по указанному числу игровых дней.",
        ).pack(anchor="w", pady=(8, 0))

        _, styles_inner, _ = make_card(
            "charts",
            "Стиль графиков",
            "линия или столбцы",
            keywords="стиль графиков линия столбцы попадания аккураси ur месяцы "
                     "scores bancho скрыть chart style line bar hidden",
        )
        style_vars: Dict[str, tk.StringVar] = {
            "hit": tk.StringVar(value=str(initial["chart_style_hit"])),
            "acc": tk.StringVar(value=str(initial["chart_style_acc"])),
            "ur": tk.StringVar(value=str(initial["chart_style_ur"])),
        }
        tk.Label(
            styles_inner, text="Графики качества", bg=CARD, fg=MUTED,
            font=("Segoe UI Semibold", 8), anchor="w",
        ).pack(anchor="w", pady=(8, 2))
        for key, label in (
            ("hit", "Попадания"),
            ("acc", "Аккураси"),
            ("ur", "Средний UR"),
        ):
            r = tk.Frame(styles_inner, bg=CARD)
            r.pack(fill="x", pady=3)
            tk.Label(
                r, text=label, bg=CARD, fg=TEXT, font=("Segoe UI", 9),
                anchor="w",
            ).pack(side="left")
            seg, _ = make_segmented(
                r, style_vars[key],
                [("line", "Линия"), ("bar", "Столбцы")],
            )
            seg.pack(side="right")

        tk.Frame(styles_inner, bg=BORDER, height=1).pack(fill="x", pady=(10, 8))
        tk.Label(
            styles_inner, text="Игры по месяцам", bg=CARD, fg=MUTED,
            font=("Segoe UI Semibold", 8), anchor="w",
        ).pack(anchor="w", pady=(0, 2))

        month_local_var = tk.StringVar(value=str(initial["month_style_local"]))
        month_official_var = tk.StringVar(
            value=str(initial["month_style_official"])
        )
        ml_row = tk.Frame(styles_inner, bg=CARD)
        ml_row.pack(fill="x", pady=3)
        tk.Label(
            ml_row, text="scores.db (моя база)", bg=CARD, fg=TEXT,
            font=("Segoe UI", 9), anchor="w",
        ).pack(side="left")
        ml_seg, _ = make_segmented(
            ml_row, month_local_var, [("bar", "Столбцы"), ("line", "Линия")]
        )
        ml_seg.pack(side="right")

        mo_row = tk.Frame(styles_inner, bg=CARD)
        mo_row.pack(fill="x", pady=3)
        tk.Label(
            mo_row, text="Bancho / сервер", bg=CARD, fg=TEXT,
            font=("Segoe UI", 9), anchor="w",
        ).pack(side="left")
        mo_seg, _ = make_segmented(
            mo_row, month_official_var,
            [("bar", "Столбцы"), ("line", "Линия"), ("hidden", "Скрыть")],
        )
        mo_seg.pack(side="right")

        add_hint(
            styles_inner,
            "Синие столбцы Bancho или сервера рисуются позади "
            "розовых столбцов базы.",
        ).pack(anchor="w", pady=(6, 0))

        _, od_inner, _ = make_card(
            "charts",
            "Общая аккураси (OD)",
            "единая шкала osu!std",
            keywords="общая аккураси od accuracy пересчёт пересчет hit errors std",
        )
        target_var = tk.StringVar(value=f"{float(initial['target_od']):g}")
        od_row = tk.Frame(od_inner, bg=CARD)
        od_row.pack(fill="x", pady=(8, 0))
        tk.Label(
            od_row, text="Целевой OD:", bg=CARD, fg=MUTED,
            font=("Segoe UI", 8),
        ).pack(side="left")
        target_box = ttk.Spinbox(
            od_row, from_=0, to=10, increment=0.5, width=7,
            textvariable=target_var,
        )
        target_box.pack(side="left", padx=(8, 10))
        od_presets_row, _ = make_presets(
            od_row, target_var,
            [("7", "7"), ("8", "8"), ("8.5", "8.5"),
             ("9", "9"), ("9.5", "9.5"), ("10", "10")],
            numeric=True,
        )
        od_presets_row.pack(side="right")

        od_notice_lbl = tk.Label(
            od_inner, text="", bg=CARD, fg=active_accent,
            font=("Segoe UI Semibold", 8), anchor="w", justify="left",
        )
        wrap_labels.append((od_notice_lbl, 44))

        od_hint_lbl = add_hint(
            od_inner,
            "Все osu!std-скоры оцениваются при этом OD. Это ≈: точные "
            "hit errors есть только у live-попыток. Изменение OD "
            "пересчитывает уже записанную историю.",
        )
        od_hint_lbl.pack(anchor="w", pady=(8, 0))

        _, player_inner, _ = make_card(
            "accounts",
            "Фильтр игрока в базе",
            "таблицы, графики и профиль",
            keywords="игрок player фильтр база все игроки filter",
        )
        try:
            player_rows = [
                (str(row[0]), int(row[1] or 0))
                for row in self.db.conn.execute(
                    """SELECT player, COUNT(*) FROM plays
                       WHERE player IS NOT NULL AND player <> ''
                       GROUP BY player ORDER BY COUNT(*) DESC"""
                ).fetchall()
            ]
        except Exception:
            player_rows = []

        player_label_to_name: Dict[str, str] = {
            "Все игроки": "",
            i18n.tr("Все игроки"): "",
            "": "",
        }
        player_name_to_label: Dict[str, str] = {"": i18n.tr("Все игроки")}
        player_values: List[str] = ["Все игроки"]
        for pname, pcount in player_rows:
            display = f"{pname} ({fmt_int(pcount)})"
            player_values.append(display)
            player_label_to_name[display] = pname
            player_label_to_name[i18n.tr(display)] = pname
            player_label_to_name[pname] = pname
            player_name_to_label[pname] = i18n.tr(display)

        init_player = str(initial["player_filter"] or "")
        if init_player and init_player not in player_name_to_label:
            player_values.append(init_player)
            player_label_to_name[init_player] = init_player
            player_name_to_label[init_player] = init_player

        player_var = tk.StringVar(
            value=player_name_to_label.get(init_player, i18n.tr("Все игроки"))
        )
        player_row = tk.Frame(player_inner, bg=CARD)
        player_row.pack(fill="x", pady=(8, 0))
        tk.Label(
            player_row, text="Показывать только:", bg=CARD, fg=MUTED,
            font=("Segoe UI", 8),
        ).pack(side="left")
        ttk.Combobox(
            player_row, textvariable=player_var, values=player_values,
            state="readonly", width=28,
        ).pack(side="left", padx=(8, 0))
        add_hint(
            player_inner,
            "«Все игроки» — показывать все скоры из базы. Фильтр применяется "
            "ко всем таблицам, графикам и профилю.",
        ).pack(anchor="w", pady=(7, 0))

        _, online_inner, accounts_head_right = make_card(
            "accounts",
            "Аккаунты и серверы",
            "Bancho и приватные серверы",
            keywords="аккаунты bancho серверы приватный сервер akatsuki ripple "
                     "ник профиль accounts server private",
        )
        osu_user_var = tk.StringVar(value=str(initial["osu_user"]))
        custom_url_var = tk.StringVar(value=self.config.custom_server_url)
        custom_user_var = tk.StringVar(value=self.config.custom_server_user)

        accounts_state: List[Dict[str, str]] = [
            dict(account) for account in (self.config.accounts or [])
        ]
        active_state = str(self.config.active_account or "osu")
        if active_state != "osu" and not any(
            account.get("id") == active_state for account in accounts_state
        ):
            active_state = "osu"

        add_account_button = tk.Button(
            accounts_head_right, text="+ Добавить",
            bg=CARD, fg=active_accent, activebackground=ROW_GROUP,
            activeforeground=active_accent, bd=0, highlightthickness=0,
            relief="flat", cursor="hand2", takefocus=0,
            font=("Segoe UI Semibold", 8), padx=6, pady=2,
        )
        add_account_button.pack(side="left", padx=(0, 6))

        accounts_box = tk.Frame(
            online_inner, bg=CARD, highlightbackground=BORDER,
            highlightthickness=1,
        )
        accounts_box.pack(fill="x", pady=(8, 0))
        accounts_rows = tk.Frame(accounts_box, bg=CARD)
        accounts_rows.pack(fill="x")
        account_form = tk.Frame(accounts_box, bg=ROW_GROUP)

        form_url_var = tk.StringVar(value="")
        form_user_var = tk.StringVar(value="")
        form_title_var = tk.StringVar(value="Новый аккаунт")
        form_edit_id: Optional[str] = None
        form_chip = ""

        def host_of(raw: str) -> str:
            value = str(raw or "").strip()
            if not value:
                return ""
            if "://" not in value:
                value = "https://" + value
            try:
                return (urllib.parse.urlsplit(value).hostname or "").lower()
            except ValueError:
                return ""

        def profile_id_of(raw: str) -> str:
            value = str(raw or "")
            match = re.search(r"/(?:u|users)/(\d+)", value)
            if not match:
                match = re.search(r"[?&]id=(\d+)", value)
            return match.group(1) if match else ""

        def account_user_label(account: Dict[str, str]) -> str:
            user = str(account.get("user") or "").strip()
            if user:
                return user
            profile_id = profile_id_of(account.get("url", ""))
            return f"ID {profile_id}" if profile_id else "ID из ссылки"

        def server_name_for(host: str) -> str:
            for name, _url, preset_host in PRIVATE_SERVERS:
                if preset_host == host:
                    return name
            return host

        def badge_spec(account: Dict[str, str]) -> Tuple[str, str]:
            host = host_of(account.get("url", ""))
            if "akatsuki" in host:
                return "AK", "#6c5ce7"
            if "ripple" in host:
                return "RP", "#00a8e8"
            name = str(account.get("name") or "").strip()
            letters = "".join(ch for ch in name if ch.isalnum())[:2].upper()
            return (letters or "SRV"), PURPLE

        def refresh_chips() -> None:
            for key, widget in chip_widgets.items():
                active = key == form_chip
                try:
                    widget.configure(
                        bg=SELECT_BG if active else CARD,
                        fg=TEXT if active else MUTED,
                        highlightbackground=PINK if active else BORDER,
                    )
                except tk.TclError:
                    pass

        def choose_chip(key: str, url: str) -> None:
            nonlocal form_chip
            form_chip = key
            if url:
                form_url_var.set(url)
                form_user_entry.focus_set()
            else:
                current_host = host_of(form_url_var.get())
                if any(
                    current_host == preset_host
                    for _name, _url, preset_host in PRIVATE_SERVERS
                ):
                    form_url_var.set("")
                form_url_entry.focus_set()
                form_url_entry.select_range(0, "end")
            refresh_chips()

        def sync_form_chip() -> None:
            nonlocal form_chip
            host = host_of(form_url_var.get())
            form_chip = ""
            if host:
                form_chip = "other"
                for name, _url, preset_host in PRIVATE_SERVERS:
                    if host == preset_host:
                        form_chip = name
                        break
            refresh_chips()

        def update_active_summary() -> None:
            if active_state == "osu":
                nick = osu_user_var.get().strip() or self.osu_user
                text = (
                    f"{i18n.tr('Активно: ')}Bancho · "
                    f"{nick or i18n.tr('ник не выбран')}"
                )
            else:
                account = next(
                    (a for a in accounts_state if a.get("id") == active_state),
                    None,
                )
                if account is None:
                    text = "Активно: Bancho"
                else:
                    label = account.get("name") or host_of(
                        account.get("url", "")
                    )
                    text = (
                        f"{i18n.tr('Активно: ')}{label} · "
                        f"{account_user_label(account)}"
                    )
            active_summary.configure(text=text)

        def apply_osu_user_now(_event=None) -> None:
            new_user = osu_user_var.get().strip()
            if not new_user:
                osu_user_var.set(self.osu_user)
                return
            if new_user == self.osu_user:
                show_toast("Ник Bancho уже сохранён")
                return
            self.osu_user = new_user
            self.config.osu_user = new_user
            saved_state["osu_user"] = new_user
            persist_config_keeping_theme_base()
            if active_state == "osu":
                self.db.set_meta("osu_profile_day", "")
                self.db.set_meta("osutrack_update_day", "")
                self._profile_fetch_user = ""
                self._reset_profile_visuals()
                self._load_profile()
                self._start_online()
                self._request_online()
                self._refresh_account_stats()
            update_active_summary()
            update_dirty()
            show_toast(f"{i18n.tr('Ник Bancho обновлён: ')}{new_user}")

        def render_accounts() -> None:
            for child in accounts_rows.winfo_children():
                child.destroy()

            official_active = active_state == "osu"
            official_bg = SELECT_BG if official_active else CARD
            official_row = tk.Frame(accounts_rows, bg=official_bg)
            official_row.pack(fill="x")
            tk.Frame(
                official_row, bg=PINK if official_active else official_bg,
                width=3,
            ).pack(side="left", fill="y")
            official_icon = self._server_icon_photo("bancho")
            if official_icon is not None:
                official_badge = tk.Label(
                    official_row, image=official_icon, bg=official_bg,
                    bd=0, highlightthickness=0,
                )
                official_badge.image = official_icon
                official_badge.pack(side="left", padx=(10, 8), pady=7)
            else:
                official_badge = tk.Frame(
                    official_row, bg=PINK, width=32, height=32
                )
                official_badge.pack_propagate(False)
                official_badge.pack(side="left", padx=(10, 8), pady=7)
                tk.Label(
                    official_badge, text="BAN", bg=PINK, fg="#ffffff",
                    font=("Segoe UI Semibold", 7),
                ).pack(expand=True)
            official_info = tk.Frame(official_row, bg=official_bg)
            official_info.pack(side="left", fill="x", expand=True, pady=6)
            nick_line = tk.Frame(official_info, bg=official_bg)
            nick_line.pack(anchor="w")
            osu_entry = ttk.Entry(
                nick_line, textvariable=osu_user_var, width=22
            )
            osu_entry.pack(side="left")
            osu_entry.bind("<Return>", apply_osu_user_now)
            tk.Button(
                nick_line, text="✓", command=apply_osu_user_now,
                bg=ROW_GROUP, fg=TEXT, activebackground=BORDER,
                activeforeground=TEXT, bd=0, highlightthickness=0,
                relief="flat", cursor="hand2", takefocus=0,
                font=("Segoe UI Semibold", 8), padx=7, pady=2,
            ).pack(side="left", padx=(5, 0))
            tk.Label(
                official_info,
                text="Bancho · ник или ID (Enter или ✓ чтобы применить)",
                bg=official_bg, fg=MUTED, font=("Segoe UI", 8),
                anchor="w",
            ).pack(anchor="w", pady=(2, 0))
            official_actions = tk.Frame(official_row, bg=official_bg)
            official_actions.pack(side="right", padx=(4, 8))
            if official_active:
                tk.Label(
                    official_actions, text="● активен", bg=official_bg,
                    fg=active_accent, font=("Segoe UI Semibold", 8),
                ).pack(side="left")
            else:
                tk.Button(
                    official_actions, text="Подключить",
                    command=lambda: activate_account("osu"),
                    bg=ROW_GROUP, fg=TEXT,
                    activebackground=BORDER, activeforeground=TEXT,
                    bd=0, highlightthickness=0, relief="flat",
                    cursor="hand2", takefocus=0,
                    font=("Segoe UI", 8), padx=8, pady=3,
                ).pack(side="left")
            tk.Frame(accounts_rows, bg=BORDER, height=1).pack(fill="x")

            if not accounts_state:
                empty_acc = tk.Label(
                    accounts_rows,
                    text="Приватные серверы не добавлены. Нажми «+ Добавить», "
                         "чтобы подключить Akatsuki, Ripple или другой сервер.",
                    bg=CARD, fg=MUTED, font=("Segoe UI", 8),
                    anchor="w", justify="left", wraplength=480,
                )
                empty_acc.pack(fill="x", padx=10, pady=10)
                return

            for index, account in enumerate(accounts_state):
                is_active = account.get("id") == active_state
                row_bg = SELECT_BG if is_active else CARD
                row = tk.Frame(accounts_rows, bg=row_bg)
                row.pack(fill="x")
                accent = tk.Frame(
                    row, bg=PINK if is_active else row_bg, width=3
                )
                accent.pack(side="left", fill="y")
                host = host_of(account.get("url", "")) or account.get(
                    "url", ""
                )
                icon_key = ""
                if "akatsuki" in host:
                    icon_key = "akatsuki"
                elif "ripple" in host:
                    icon_key = "ripple"
                icon = (
                    self._server_icon_photo(icon_key) if icon_key else None
                )
                if icon is not None:
                    badge = tk.Label(
                        row, image=icon, bg=row_bg, bd=0,
                        highlightthickness=0,
                    )
                    badge.image = icon
                    badge.pack(side="left", padx=(10, 8), pady=7)
                else:
                    badge_text, badge_color = badge_spec(account)
                    badge = tk.Frame(
                        row, bg=badge_color, width=32, height=32
                    )
                    badge.pack_propagate(False)
                    badge.pack(side="left", padx=(10, 8), pady=7)
                    tk.Label(
                        badge, text=badge_text, bg=badge_color,
                        fg="#ffffff", font=("Segoe UI Semibold", 8),
                    ).pack(expand=True)
                info = tk.Frame(row, bg=row_bg)
                info.pack(side="left", fill="x", expand=True, pady=6)
                user_text = account_user_label(account)
                server_name = str(account.get("name") or "").strip()
                if server_name and server_name.casefold() != host.casefold():
                    subtitle = f"{server_name} · {host}"
                else:
                    subtitle = host
                name_label = tk.Label(
                    info, text=user_text, bg=row_bg, fg=TEXT,
                    font=("Segoe UI Semibold", 9), anchor="w",
                )
                name_label.pack(fill="x")
                subtitle_label = tk.Label(
                    info, text=subtitle, bg=row_bg, fg=MUTED,
                    font=("Segoe UI", 8), anchor="w",
                )
                subtitle_label.pack(fill="x")
                actions = tk.Frame(row, bg=row_bg)
                actions.pack(side="right", padx=(4, 8))
                if is_active:
                    tk.Label(
                        actions, text="● активен", bg=row_bg,
                        fg=active_accent,
                        font=("Segoe UI Semibold", 8),
                    ).pack(side="left", padx=(0, 6))
                else:
                    tk.Button(
                        actions, text="Подключить",
                        command=lambda a=account["id"]: activate_account(a),
                        bg=ROW_GROUP, fg=TEXT,
                        activebackground=BORDER, activeforeground=TEXT,
                        bd=0, highlightthickness=0, relief="flat",
                        cursor="hand2", takefocus=0,
                        font=("Segoe UI", 8), padx=8, pady=3,
                    ).pack(side="left", padx=(0, 6))
                tk.Button(
                    actions, text="✎",
                    command=lambda a=account["id"]: open_account_form(a),
                    bg=row_bg, fg=MUTED, activebackground=row_bg,
                    activeforeground=TEXT, bd=0, highlightthickness=0,
                    relief="flat", cursor="hand2", takefocus=0,
                    font=("Segoe UI", 9), padx=3, pady=1,
                ).pack(side="left")
                tk.Button(
                    actions, text="×",
                    command=lambda a=account["id"]: remove_account(a),
                    bg=row_bg, fg=MUTED, activebackground=row_bg,
                    activeforeground=ERROR, bd=0, highlightthickness=0,
                    relief="flat", cursor="hand2", takefocus=0,
                    font=("Segoe UI", 10), padx=3, pady=0,
                ).pack(side="left")
                if index < len(accounts_state) - 1:
                    tk.Frame(accounts_rows, bg=BORDER, height=1).pack(
                        fill="x"
                    )
                if not is_active:
                    targets = [
                        row, accent, badge, info, actions,
                        name_label, subtitle_label,
                    ]
                    hover_job: List[Optional[str]] = [None]

                    def paint(color, targets=targets, old=row_bg):
                        for widget in targets:
                            try:
                                current = widget.cget("bg")
                                if current in (old, ROW_GROUP):
                                    widget.configure(bg=color)
                            except tk.TclError:
                                pass

                    def on_enter(_event, hjob=hover_job, pfn=paint):
                        if hjob[0] is not None:
                            row.after_cancel(hjob[0])
                            hjob[0] = None
                        pfn(ROW_GROUP)

                    def on_leave(_event, hjob=hover_job, pfn=paint, rbg=row_bg):
                        if hjob[0] is not None:
                            row.after_cancel(hjob[0])
                        hjob[0] = row.after(25, lambda: pfn(rbg))

                    for widget in targets:
                        widget.bind("<Enter>", on_enter, add="+")
                        widget.bind("<Leave>", on_leave, add="+")

        def activate_account(account_id: str) -> None:
            nonlocal active_state
            if account_id == "osu":
                nick = osu_user_var.get().strip() or self.osu_user
                if not nick:
                    messagebox.showinfo(
                        "Аккаунт", "Укажи ник или ID на osu!",
                        parent=window,
                    )
                    return
                self.osu_user = nick
                self.config.osu_user = nick
                saved_state["osu_user"] = nick
                osu_user_var.set(nick)
                active_state = "osu"
                self.config.accounts = [dict(a) for a in accounts_state]
                self.config.active_account = "osu"
                custom_url_var.set("")
                custom_user_var.set("")
                persist_config_keeping_theme_base()
                self.db.set_meta("osu_profile_day", "")
                self.db.set_meta("osutrack_update_day", "")
                self._profile_fetch_user = ""
                self._reset_profile_visuals()
                self._load_profile()
                self._start_online()
                self._request_online()
                self._refresh_account_stats()
                render_accounts()
                update_active_summary()
                update_dirty()
                show_toast("Подключён Bancho")
                return
            account = next(
                (a for a in accounts_state if a.get("id") == account_id),
                None,
            )
            if account is None:
                return
            active_state = account_id
            self.config.accounts = [dict(a) for a in accounts_state]
            self.config.active_account = active_state
            custom_url_var.set(account.get("url", ""))
            custom_user_var.set(account.get("user", ""))
            persist_config_keeping_theme_base()
            self._profile_fetch_user = ""
            self._reset_profile_visuals()
            self._load_profile()
            self._stop_online()
            label = account.get("name") or host_of(account.get("url", ""))
            self._set_status(f"Загружаю профиль с {label}…")
            self._request_profile_for(self.profile_user)
            self._refresh_account_stats()
            render_accounts()
            update_active_summary()
            show_toast(f"{i18n.tr('Подключён сервер: ')}{label}")

        def open_account_form(account_id: Optional[str] = None) -> None:
            nonlocal form_edit_id
            form_edit_id = account_id
            if account_id:
                account = next(
                    (a for a in accounts_state if a.get("id") == account_id),
                    None,
                )
                if account is None:
                    return
                form_title_var.set("Изменить аккаунт")
                form_url_var.set(account.get("url", ""))
                form_user_var.set(account.get("user", ""))
            else:
                form_title_var.set("Новый аккаунт")
                form_url_var.set("")
                form_user_var.set(
                    osu_user_var.get().strip() or self.osu_user
                )
            form_save_button.configure(
                text="Сохранить" if account_id else "Сохранить и подключить"
            )
            sync_form_chip()
            account_form.pack(fill="x")
            add_account_button.configure(text="− Скрыть")
            window.update_idletasks()
            sync_scroll()
            form_url_entry.focus_set()
            form_url_entry.select_range(0, "end")
            try:
                offset = account_form.winfo_rooty() - body.winfo_rooty() - 70
                total = max(1, body.winfo_height())
                first, last = canvas.yview()
                if not (first <= 0.0 and last >= 1.0):
                    canvas.yview_moveto(max(0.0, min(1.0, offset / total)))
            except tk.TclError:
                pass

        def hide_account_form() -> None:
            account_form.pack_forget()
            add_account_button.configure(text="+ Добавить")
            sync_scroll()

        def save_account_form() -> None:
            nonlocal active_state, form_edit_id
            raw_url = form_url_var.get().strip()
            user = form_user_var.get().strip()
            if not raw_url:
                messagebox.showerror(
                    "Аккаунт", "Укажи адрес сервера.", parent=window
                )
                form_url_entry.focus_set()
                return
            url = raw_url if "://" in raw_url else "https://" + raw_url
            url = url.rstrip("/")
            has_id = bool(
                re.search(r"/(?:u|users)/\d+", url)
                or re.search(r"[?&]id=\d+", url)
            )
            if not user and not has_id:
                messagebox.showerror(
                    "Аккаунт",
                    "Укажи ник на сервере или вставь ссылку с ID.",
                    parent=window,
                )
                form_user_entry.focus_set()
                return
            host = host_of(url)
            if not host:
                messagebox.showerror(
                    "Аккаунт", "Не удалось разобрать адрес сервера.",
                    parent=window,
                )
                return
            name = server_name_for(host)
            new_profile_id = profile_id_of(url)

            def is_duplicate(candidate: Dict[str, str]) -> bool:
                if candidate.get("id") == form_edit_id:
                    return False
                if host_of(candidate.get("url", "")) != host:
                    return False
                candidate_user = str(
                    candidate.get("user") or ""
                ).casefold()
                if user:
                    return candidate_user == user.casefold()
                candidate_id = profile_id_of(candidate.get("url", ""))
                return bool(
                    new_profile_id and candidate_id == new_profile_id
                )

            duplicate = next(
                (a for a in accounts_state if is_duplicate(a)), None
            )
            if duplicate is not None:
                messagebox.showinfo(
                    "Аккаунт", "Такой аккаунт уже добавлен.",
                    parent=window,
                )
                return
            edited_active = (
                form_edit_id is not None and form_edit_id == active_state
            )
            if form_edit_id:
                account = next(
                    (a for a in accounts_state if a.get("id") == form_edit_id),
                    None,
                )
                if account is None:
                    return
                account.update({"name": name, "url": url, "user": user})
                account_id = account["id"]
            else:
                account_id = uuid.uuid4().hex[:10]
                accounts_state.append({
                    "id": account_id,
                    "name": name,
                    "url": url,
                    "user": user,
                })
            self.config.accounts = [dict(a) for a in accounts_state]
            hide_account_form()
            if form_edit_id is None or edited_active:
                activate_account(account_id)
            else:
                self.config.active_account = active_state
                persist_config_keeping_theme_base()
                render_accounts()
                update_active_summary()
                show_toast("Аккаунт сохранён")
            form_edit_id = None

        def remove_account(account_id: str) -> None:
            nonlocal active_state, form_edit_id
            account = next(
                (a for a in accounts_state if a.get("id") == account_id),
                None,
            )
            if account is None:
                return
            label = account.get("name") or host_of(account.get("url", ""))
            who = account_user_label(account)
            if not messagebox.askyesno(
                "Удалить аккаунт",
                f"{i18n.tr('Удалить ')}{who} ({label})?",
                parent=window,
            ):
                return
            if form_edit_id == account_id:
                hide_account_form()
                form_edit_id = None
            accounts_state.remove(account)
            self.config.accounts = [dict(a) for a in accounts_state]
            if active_state == account_id:
                active_state = "osu"
                self.config.active_account = "osu"
                custom_url_var.set("")
                custom_user_var.set("")
                persist_config_keeping_theme_base()
                self._profile_fetch_user = ""
                self._reset_profile_visuals()
                self._load_profile()
                self._start_online()
                self._request_online()
                self._refresh_account_stats()
            else:
                self.config.active_account = active_state
                persist_config_keeping_theme_base()
            render_accounts()
            update_active_summary()
            show_toast("Аккаунт удалён")

        tk.Frame(account_form, bg=BORDER, height=1).pack(fill="x")
        form_inner = tk.Frame(account_form, bg=ROW_GROUP)
        form_inner.pack(fill="x", padx=10, pady=8)
        form_inner.columnconfigure(1, weight=1)
        tk.Label(
            form_inner, textvariable=form_title_var, bg=ROW_GROUP,
            fg=TEXT, font=("Segoe UI Semibold", 9), anchor="w",
        ).grid(row=0, column=0, columnspan=2, sticky="w")
        chips_row = tk.Frame(form_inner, bg=ROW_GROUP)
        chips_row.grid(row=1, column=0, columnspan=2, sticky="w", pady=(5, 6))
        chip_widgets: Dict[str, tk.Label] = {}
        chip_defs = [
            (name, name, url) for name, url, _host in PRIVATE_SERVERS
        ]
        chip_defs.append(("Другой сервер", "other", ""))
        for label, key, url in chip_defs:
            chip = tk.Label(
                chips_row, text=label, bg=CARD, fg=MUTED,
                font=("Segoe UI", 8), padx=8, pady=3,
                highlightthickness=1, highlightbackground=BORDER,
                cursor="hand2",
            )
            chip.pack(side="left", padx=(0, 4))
            chip.bind(
                "<Button-1>",
                lambda _event, k=key, u=url: choose_chip(k, u),
            )
            chip.bind(
                "<Enter>",
                lambda _event, k=key: (
                    None if k == form_chip
                    else _event.widget.configure(bg=ROW_GROUP)
                ),
            )
            chip.bind("<Leave>", lambda _event: refresh_chips())
            chip_widgets[key] = chip
        tk.Label(
            form_inner, text="Адрес:", bg=ROW_GROUP, fg=MUTED,
            font=("Segoe UI", 8), anchor="w",
        ).grid(row=2, column=0, sticky="w", pady=2)
        form_url_entry = ttk.Entry(
            form_inner, textvariable=form_url_var, width=34
        )
        form_url_entry.grid(row=2, column=1, sticky="ew", padx=(8, 0), pady=2)
        tk.Label(
            form_inner, text="Ник:", bg=ROW_GROUP, fg=MUTED,
            font=("Segoe UI", 8), anchor="w",
        ).grid(row=3, column=0, sticky="w", pady=2)
        form_user_entry = ttk.Entry(
            form_inner, textvariable=form_user_var, width=26
        )
        form_user_entry.grid(row=3, column=1, sticky="ew", padx=(8, 0), pady=2)
        form_buttons = tk.Frame(form_inner, bg=ROW_GROUP)
        form_buttons.grid(
            row=4, column=0, columnspan=2, sticky="w", pady=(7, 0)
        )
        form_save_button = tk.Button(
            form_buttons, text="Сохранить", command=save_account_form,
            bg=PINK, fg=primary_fg, activebackground="#ff7fb8",
            activeforeground=primary_fg, bd=0, highlightthickness=0,
            relief="flat", cursor="hand2", takefocus=0,
            font=("Segoe UI Semibold", 8), padx=12, pady=4,
        )
        form_save_button.pack(side="left")
        tk.Button(
            form_buttons, text="Отмена", command=hide_account_form,
            bg=ROW_GROUP, fg=MUTED, activebackground=BORDER,
            activeforeground=TEXT, bd=0, highlightthickness=0,
            relief="flat", cursor="hand2", takefocus=0,
            font=("Segoe UI", 8), padx=10, pady=4,
        ).pack(side="left", padx=(6, 0))
        for entry in (form_url_entry, form_user_entry):
            entry.bind("<Return>", lambda _event: save_account_form())
            entry.bind("<Escape>", lambda _event: (hide_account_form(), "break")[1])
        form_url_entry.bind("<KeyRelease>", lambda _event: sync_form_chip())
        form_url_entry.bind("<FocusOut>", lambda _event: sync_form_chip())
        add_account_button.configure(
            command=lambda: (
                hide_account_form()
                if account_form.winfo_manager()
                else open_account_form(None)
            )
        )

        active_summary = add_hint(online_inner, "")
        active_summary.pack(fill="x", pady=(6, 0))
        add_hint(
            online_inner,
            "Приватные серверы сохраняются сразу. Активный сервер используется "
            "для профиля. osu!Track обновляется только для Bancho.",
        ).pack(anchor="w", pady=(3, 0))
        render_accounts()
        update_active_summary()

        _, api_inner, _ = make_card(
            "accounts",
            "osu!Track и osu! API v2",
            "онлайн-обновление",
            keywords="osutrack osu!track api v2 client id secret ключи обновить "
                     "профиль статистика bancho",
        )
        osutrack_var = tk.BooleanVar(value=bool(initial["osutrack_enabled"]))
        client_id_var = tk.StringVar(value=str(initial["osu_client_id"]))
        client_secret_var = tk.StringVar(
            value=str(initial["osu_client_secret"])
        )

        track_row = tk.Frame(api_inner, bg=CARD)
        track_row.pack(fill="x", pady=(8, 0))
        ttk.Checkbutton(
            track_row,
            text="Раз в день отправлять статистику в osu!Track",
            variable=osutrack_var,
        ).pack(side="left")

        def refresh_online_now() -> None:
            new_nick = osu_user_var.get().strip() or self.osu_user
            self.osu_user = new_nick
            self.config.osu_user = new_nick
            self.config.osutrack_enabled = bool(osutrack_var.get())
            self.config.osu_client_id = client_id_var.get().strip()
            self.config.osu_client_secret = client_secret_var.get().strip()
            saved_state["osu_user"] = new_nick
            saved_state["osutrack_enabled"] = self.config.osutrack_enabled
            saved_state["osu_client_id"] = self.config.osu_client_id
            saved_state["osu_client_secret"] = self.config.osu_client_secret
            persist_config_keeping_theme_base()
            self._profile_fetch_user = ""
            self.db.set_meta("osu_profile_day", "")
            self._start_online()
            self._request_online()
            update_dirty()
            show_toast("Обновление профиля запущено…")

        ttk.Button(
            track_row, text="Обновить сейчас", command=refresh_online_now,
        ).pack(side="right")

        tk.Frame(api_inner, bg=BORDER, height=1).pack(fill="x", pady=(10, 8))
        api_head = tk.Frame(api_inner, bg=CARD)
        api_head.pack(fill="x")
        tk.Label(
            api_head, text="osu! API v2 (необязательно)", bg=CARD, fg=TEXT,
            font=("Segoe UI Semibold", 9), anchor="w",
        ).pack(side="left")
        api_status_lbl = tk.Label(
            api_head, text="", bg=CARD, fg=MUTED, font=("Segoe UI", 8),
        )
        api_status_lbl.pack(side="right")

        api_grid = tk.Frame(api_inner, bg=CARD)
        api_grid.pack(fill="x", pady=(6, 0))
        api_grid.columnconfigure(1, weight=1)
        tk.Label(
            api_grid, text="Client ID:", bg=CARD, fg=MUTED,
            font=("Segoe UI", 8), anchor="w",
        ).grid(row=0, column=0, sticky="w", pady=3)
        ttk.Entry(
            api_grid, textvariable=client_id_var,
        ).grid(row=0, column=1, columnspan=2, sticky="ew", padx=(8, 0), pady=3)

        tk.Label(
            api_grid, text="Client Secret:", bg=CARD, fg=MUTED,
            font=("Segoe UI", 8), anchor="w",
        ).grid(row=1, column=0, sticky="w", pady=3)
        secret_visible = [False]
        secret_entry = ttk.Entry(
            api_grid, textvariable=client_secret_var, show="•",
        )
        secret_entry.grid(row=1, column=1, sticky="ew", padx=(8, 6), pady=3)

        def toggle_secret() -> None:
            secret_visible[0] = not secret_visible[0]
            try:
                secret_entry.configure(show="" if secret_visible[0] else "•")
                secret_toggle_btn.configure(
                    text="Скрыть" if secret_visible[0] else "Показать"
                )
            except tk.TclError:
                pass

        secret_toggle_btn = ttk.Button(
            api_grid, text="Показать", command=toggle_secret, width=10,
        )
        secret_toggle_btn.grid(row=1, column=2, sticky="e", pady=3)

        add_hint(
            api_inner,
            "По умолчанию данные берутся с публичной страницы osu.ppy.sh. "
            "Ключи хранятся только в config.json; соблюдается лимит "
            "не более 1 запроса в секунду.",
        ).pack(anchor="w", pady=(6, 0))

        _, folder_inner, folder_head_right = make_card(
            "tracker",
            "Папка osu!",
            "scores.db и osu!.db",
            keywords="папка osu путь scores.db osu!.db songs найти открыть "
                     "folder path directory",
        )
        osu_status_lbl = tk.Label(
            folder_head_right, text="", bg=CARD, fg=MUTED,
            font=("Segoe UI Semibold", 8),
        )
        osu_status_lbl.pack(side="left", padx=(0, 6))

        path_box = tk.Frame(
            folder_inner, bg=ROW_GROUP, highlightbackground=BORDER,
            highlightthickness=1,
        )
        path_box.pack(fill="x", pady=(8, 0))
        self.path_label = tk.Label(
            path_box, text=self.osu_dir or "не выбрана",
            bg=ROW_GROUP, fg=TEXT, font=("Segoe UI", 9),
            anchor="w", justify="left", padx=10, pady=8, wraplength=480,
        )
        self.path_label.pack(fill="x")
        wrap_labels.append((self.path_label, 64))

        path_actions = tk.Frame(folder_inner, bg=CARD)
        path_actions.pack(fill="x", pady=(8, 0))
        ttk.Button(
            path_actions, text="Изменить…",
            command=lambda: self._choose_dir(parent=window),
        ).pack(side="left")
        open_osu_btn = ttk.Button(
            path_actions, text="Открыть папку",
            command=self._open_osu_folder,
        )
        open_osu_btn.pack(side="left", padx=(6, 0))

        def autodetect_osu_dir() -> None:
            found = detect_osu_dir()
            if not found or not is_osu_dir(found):
                show_toast("Папка osu! не найдена автоматически", error=True)
                return
            if found == self.osu_dir:
                show_toast("Эта папка osu! уже выбрана")
                return
            self.osu_dir = found
            self.config.osu_dir = found
            persist_config_keeping_theme_base()
            self._update_path_label()
            self._set_status("Папка osu! сохранена. Читаю историю…")
            self._start_worker()
            self._stop_live()
            self._start_live()
            show_toast("Папка osu! найдена и подключена")

        ttk.Button(
            path_actions, text="Найти автоматически",
            command=autodetect_osu_dir,
        ).pack(side="left", padx=(6, 0))

        def refresh_osu_path_ui() -> None:
            cur_dir = str(self.osu_dir or "").strip()
            valid = bool(cur_dir and is_osu_dir(cur_dir))
            exists = bool(cur_dir and Path(cur_dir).is_dir())
            try:
                if valid:
                    osu_status_lbl.configure(
                        text="● Найдены scores.db и osu!.db", fg=GREEN
                    )
                elif exists:
                    osu_status_lbl.configure(
                        text="● Нет scores.db или osu!.db", fg=ORANGE
                    )
                else:
                    osu_status_lbl.configure(
                        text="● Не выбрана", fg=ERROR
                    )
                open_osu_btn.configure(
                    state="normal" if exists else "disabled"
                )
            except tk.TclError:
                pass

        self._settings_path_refresh = refresh_osu_path_ui
        refresh_osu_path_ui()

        _, behavior_inner, _ = make_card(
            "tracker",
            "Запуск и окно",
            "автозапуск и трей",
            keywords="автозапуск windows вход фоновый трекер трей закрытие "
                     "свернуть autostart tray startup",
        )
        self.autostart_var = tk.BooleanVar(value=self._autostart_state())
        autostart_row = tk.Frame(behavior_inner, bg=CARD)
        autostart_row.pack(fill="x", pady=(8, 0))
        ttk.Checkbutton(
            autostart_row,
            text="Запускать фоновый трекер при входе в Windows",
            variable=self.autostart_var,
            command=self._toggle_autostart,
        ).pack(side="left")
        tk.Label(
            autostart_row, text="сразу", bg=ROW_GROUP, fg=MUTED,
            font=("Segoe UI", 8), padx=6, pady=1,
        ).pack(side="right")

        self.tray_var = tk.BooleanVar(value=bool(initial["minimize_to_tray"]))
        ttk.Checkbutton(
            behavior_inner,
            text="Скрывать в трей при закрытии окна",
            variable=self.tray_var,
        ).pack(anchor="w", pady=(6, 0))

        add_hint(
            behavior_inner,
            "Фейлы, незавершённые попытки, UR и новые результаты трекер "
            "пишет сразу, даже когда окно закрыто.",
        ).pack(anchor="w", pady=(6, 0))

        _, poll_inner, _ = make_card(
            "tracker",
            "Синхронизация scores.db",
            "период проверки",
            keywords="период опроса интервал scores.db синхронизация диск "
                     "poll interval sync",
        )
        interval_var = tk.StringVar(value=str(int(initial["interval"])))
        interval_row = tk.Frame(poll_inner, bg=CARD)
        interval_row.pack(fill="x", pady=(8, 0))
        tk.Label(
            interval_row, text="Период опроса:", bg=CARD, fg=MUTED,
            font=("Segoe UI", 8),
        ).pack(side="left")
        ttk.Spinbox(
            interval_row, from_=5, to=600, increment=5, width=6,
            textvariable=interval_var,
        ).pack(side="left", padx=(8, 0))
        tk.Label(
            interval_row, text="сек", bg=CARD, fg=MUTED,
            font=("Segoe UI", 8),
        ).pack(side="left", padx=(4, 10))
        poll_presets_row, _ = make_presets(
            interval_row, interval_var,
            [("5", "5 с"), ("10", "10 с"), ("20", "20 с"),
             ("30", "30 с"), ("60", "60 с")],
            numeric=True,
        )
        poll_presets_row.pack(side="right")

        add_hint(
            poll_inner,
            "Влияет только на проверку scores.db: больше период — меньше "
            "нагрузка на диск. Для фонового процесса применится после "
            "перезапуска.",
        ).pack(anchor="w", pady=(7, 0))

        _, backup_inner, _ = make_card(
            "data",
            "Резервные копии",
            "папка backups",
            keywords="бэкап бэкапы резервные копии backup backups интервал хранить",
        )
        backup_info_var = tk.StringVar(value="")

        def refresh_backup_info() -> None:
            try:
                files = sorted(
                    BACKUP_DIR.glob("play_log-*.db"),
                    key=lambda p: p.stat().st_mtime,
                )
            except OSError:
                files = []
            if files:
                latest = datetime.fromtimestamp(
                    files[-1].stat().st_mtime
                ).strftime("%d.%m.%Y %H:%M")
                text = (
                    f"{i18n.tr('Копий в backups: ')}{len(files)}"
                    f" · {i18n.tr('последняя')} {latest}"
                )
            else:
                text = i18n.tr("Резервных копий пока нет")
            backup_info_var.set(text)

        refresh_backup_info()
        backup_info_box = tk.Frame(
            backup_inner, bg=ROW_GROUP, highlightbackground=BORDER,
            highlightthickness=1,
        )
        backup_info_box.pack(fill="x", pady=(8, 0))
        tk.Label(
            backup_info_box, textvariable=backup_info_var,
            bg=ROW_GROUP, fg=TEXT, font=("Segoe UI", 8),
            anchor="w", padx=10, pady=6,
        ).pack(fill="x")

        backup_interval_var = tk.StringVar(
            value=str(int(initial["backup_interval_hours"]))
        )
        backup_keep_var = tk.StringVar(
            value=str(int(initial["backup_keep"]))
        )
        backup_fields = tk.Frame(backup_inner, bg=CARD)
        backup_fields.pack(fill="x", pady=(9, 0))
        tk.Label(
            backup_fields, text="Делать копию каждые:", bg=CARD, fg=MUTED,
            font=("Segoe UI", 8),
        ).pack(side="left")
        ttk.Spinbox(
            backup_fields, from_=1, to=168, width=5,
            textvariable=backup_interval_var,
        ).pack(side="left", padx=(6, 0))
        tk.Label(
            backup_fields, text="ч", bg=CARD, fg=MUTED,
            font=("Segoe UI", 8),
        ).pack(side="left", padx=(4, 16))
        tk.Label(
            backup_fields, text="Хранить последних:", bg=CARD, fg=MUTED,
            font=("Segoe UI", 8),
        ).pack(side="left")
        ttk.Spinbox(
            backup_fields, from_=1, to=50, width=4,
            textvariable=backup_keep_var,
        ).pack(side="left", padx=(6, 0))
        tk.Label(
            backup_fields, text="шт", bg=CARD, fg=MUTED,
            font=("Segoe UI", 8),
        ).pack(side="left", padx=(4, 0))

        def backup_now() -> None:
            try:
                interval_h = max(1, min(168, int(backup_interval_var.get())))
            except (TypeError, ValueError):
                interval_h = int(self.config.backup_interval_hours)
            try:
                keep_n = max(1, min(50, int(backup_keep_var.get())))
            except (TypeError, ValueError):
                keep_n = int(self.config.backup_keep)
            self.config.backup_interval_hours = interval_h
            self.config.backup_keep = keep_n
            saved_state["backup_interval_hours"] = interval_h
            saved_state["backup_keep"] = keep_n
            persist_config_keeping_theme_base()
            path = self.db.backup_to(BACKUP_DIR, keep=keep_n)
            refresh_backup_info()
            update_dirty()
            if path is not None:
                self._set_status(f"Бэкап создан: {path.name}")
                show_toast(f"Бэкап создан: {path.name}")
            else:
                self._set_status("Не удалось создать бэкап", error=True)
                show_toast("Не удалось создать бэкап", error=True)

        backup_btns = tk.Frame(backup_inner, bg=CARD)
        backup_btns.pack(fill="x", pady=(9, 0))
        ttk.Button(
            backup_btns, text="Сделать бэкап сейчас", command=backup_now,
        ).pack(side="left")
        ttk.Button(
            backup_btns, text="Открыть бэкапы", command=self._open_backup_dir,
        ).pack(side="left", padx=(6, 0))

        _, db_inner, _ = make_card(
            "data",
            "База данных и файлы",
            "play_log.db и журнал",
            keywords="база данных sqlite размер сжать vacuum папка данных "
                     "журнал лог log database compact",
        )
        db_size_var = tk.StringVar(value="")

        def refresh_db_summary() -> None:
            base_text = self._db_size_text()
            try:
                row = self.db.conn.execute(
                    "SELECT COUNT(*), COUNT(DISTINCT md5) FROM plays"
                ).fetchone()
                total_p = int(row[0] or 0) if row else 0
                total_m = int(row[1] or 0) if row else 0
                extra = (
                    f" · {fmt_int(total_p)} "
                    f"{plural(total_p, 'игра', 'игры', 'игр')}"
                    f" · {fmt_int(total_m)} "
                    f"{plural(total_m, 'карта', 'карты', 'карт')}"
                )
            except Exception:
                extra = ""
            db_size_var.set(base_text + extra)

        refresh_db_summary()
        db_info_box = tk.Frame(
            db_inner, bg=ROW_GROUP, highlightbackground=BORDER,
            highlightthickness=1,
        )
        db_info_box.pack(fill="x", pady=(8, 0))
        tk.Label(
            db_info_box, textvariable=db_size_var, bg=ROW_GROUP, fg=TEXT,
            font=("Segoe UI", 8), anchor="w", padx=10, pady=6,
        ).pack(fill="x")

        cache_size_var = tk.StringVar(value=self._cache_size_text())
        cache_info_box = tk.Frame(
            db_inner, bg=ROW_GROUP, highlightbackground=BORDER,
            highlightthickness=1,
        )
        cache_info_box.pack(fill="x", pady=(6, 0))
        tk.Label(
            cache_info_box, textvariable=cache_size_var, bg=ROW_GROUP, fg=TEXT,
            font=("Segoe UI", 8), anchor="w", padx=10, pady=6,
        ).pack(fill="x")

        def compact_db_now() -> None:
            self._compact_database(db_size_var)
            show_toast("Оптимизация базы завершена")

        def clear_cache_now() -> None:
            removed = self._clear_image_cache()
            cache_size_var.set(self._cache_size_text())
            show_toast(
                f"{i18n.tr('Кэш картинок очищен:')} {fmt_int(removed)}"
            )

        db_btns = tk.Frame(db_inner, bg=CARD)
        db_btns.pack(fill="x", pady=(9, 0))
        ttk.Button(
            db_btns, text="Сжать базу", command=compact_db_now,
        ).pack(side="left")
        ttk.Button(
            db_btns, text="Открыть папку данных", command=self._open_data_dir,
        ).pack(side="left", padx=(6, 0))
        ttk.Button(
            db_btns, text="Открыть журнал", command=self._open_log_file,
        ).pack(side="left", padx=(6, 0))

        cache_btns = tk.Frame(db_inner, bg=CARD)
        cache_btns.pack(fill="x", pady=(6, 0))
        ttk.Button(
            cache_btns, text="Открыть кэш", command=self._open_cache_dir,
        ).pack(side="left")
        ttk.Button(
            cache_btns, text="Очистить кэш", command=clear_cache_now,
        ).pack(side="left", padx=(6, 0))
        ttk.Button(
            cache_btns, text="Папка логов", command=self._open_logs_dir,
        ).pack(side="left", padx=(6, 0))

        _, maint_inner, _ = make_card(
            "data",
            "Импорт, экспорт и обслуживание",
            "CSV · реплеи · PP",
            keywords="импорт экспорт csv excel реплеи osr пересчитать пересчет "
                     "pp обслуживание import export replays recalculate",
        )
        maint_grid = tk.Frame(maint_inner, bg=CARD)
        maint_grid.pack(fill="x", pady=(8, 0))
        maint_grid.columnconfigure(0, weight=1, uniform="data_tiles")
        maint_grid.columnconfigure(1, weight=1, uniform="data_tiles")

        def run_import_replays() -> None:
            if not self.osu_dir:
                show_toast("Сначала выбери папку osu!", error=True)
                return
            if self._replay_import_running:
                show_toast("Импорт реплеев уже выполняется…")
                return
            self._import_replays_async()
            show_toast("Сканирование реплеев запущено…")

        def run_recalc_pp() -> None:
            if not PP_AVAILABLE:
                show_toast("Расчёт PP недоступен", error=True)
                return
            if not self.osu_dir:
                show_toast("Сначала выбери папку osu!", error=True)
                return
            self._recalculate_pp()
            show_toast("Пересчёт PP запущен в фоне…")

        maint_items = (
            ("Импорт CSV", "Загрузить историю из таблицы",
             lambda: (self._import_csv(parent=window), refresh_db_summary())),
            ("Экспорт CSV", "Сохранить историю в Excel / CSV",
             lambda: self._export_csv(parent=window)),
            ("Импорт реплеев", "Просканировать .osr из папки osu!",
             run_import_replays),
            ("Пересчитать PP", "Обновить PP всех osu!std скоров",
             run_recalc_pp),
        )
        for idx, (btn_text, desc, cmd) in enumerate(maint_items):
            r, c = divmod(idx, 2)
            tile = tk.Frame(
                maint_grid, bg=ROW_GROUP, highlightbackground=BORDER,
                highlightthickness=1,
            )
            tile.grid(
                row=r, column=c, sticky="nsew",
                padx=(0 if c == 0 else 6, 0),
                pady=(0 if r == 0 else 6, 0),
            )
            tile_in = tk.Frame(tile, bg=ROW_GROUP)
            tile_in.pack(fill="both", expand=True, padx=10, pady=8)
            ttk.Button(tile_in, text=btn_text, command=cmd).pack(fill="x")
            tk.Label(
                tile_in, text=desc, bg=ROW_GROUP, fg=MUTED,
                font=("Segoe UI", 8), anchor="w", justify="left",
            ).pack(anchor="w", pady=(5, 0))

        def parse_int(raw: str, default: int, lo: int, hi: int) -> int:
            try:
                val = int(float(str(raw).replace("%", "").replace(",", ".").strip()))
                return max(lo, min(hi, val))
            except (TypeError, ValueError):
                return default

        def parse_od_or_none(raw: str) -> Optional[float]:
            try:
                return max(0.0, min(10.0, float(str(raw).replace(",", ".").strip())))
            except (TypeError, ValueError):
                return None

        def current_language_code() -> str:
            lbl = str(language_var.get()).strip()
            code = lang_label_to_code.get(lbl)
            if code is None:
                code = lang_label_to_code.get(i18n.untr(lbl), "system")
            return code

        def current_player_name() -> str:
            lbl = str(player_var.get()).strip()
            if lbl in player_label_to_name:
                return player_label_to_name[lbl]
            untr_lbl = i18n.untr(lbl)
            if untr_lbl in player_label_to_name:
                return player_label_to_name[untr_lbl]
            if untr_lbl.casefold() in ("", "все игроки", "все"):
                return ""
            return untr_lbl

        def read_draft_values(theme_override: Optional[str] = None) -> Dict[str, object]:
            od_val = parse_od_or_none(target_var.get())
            return {
                "theme": (
                    theme_override
                    if theme_override is not None
                    else str(theme_var.get() or "system")
                ),
                "font_scale": parse_int(
                    font_scale_var.get(), int(saved_state["font_scale"]), 80, 160
                ),
                "background_image": background_var.get().strip(),
                "background_mode": str(background_mode_var.get() or "cover"),
                "background_tint": bool(tint_var.get()),
                "language": current_language_code(),
                "quality_days": parse_int(
                    period_var.get(), int(saved_state["quality_days"]), 1, 3650
                ),
                "quality_mode": (
                    "month" if str(quality_mode_var.get()) == "month" else "days"
                ),
                "chart_style_hit": (
                    "bar" if str(style_vars["hit"].get()) == "bar" else "line"
                ),
                "chart_style_acc": (
                    "bar" if str(style_vars["acc"].get()) == "bar" else "line"
                ),
                "chart_style_ur": (
                    "bar" if str(style_vars["ur"].get()) == "bar" else "line"
                ),
                "month_style_local": (
                    "line" if str(month_local_var.get()) == "line" else "bar"
                ),
                "month_style_official": (
                    str(month_official_var.get())
                    if str(month_official_var.get()) in ("bar", "line", "hidden")
                    else "bar"
                ),
                "target_od": (
                    od_val if od_val is not None else float(saved_state["target_od"])
                ),
                "player_filter": current_player_name(),
                "osu_user": osu_user_var.get().strip() or self.osu_user,
                "osutrack_enabled": bool(osutrack_var.get()),
                "osu_client_id": client_id_var.get().strip(),
                "osu_client_secret": client_secret_var.get().strip(),
                "minimize_to_tray": bool(self.tray_var.get()),
                "interval": parse_int(
                    interval_var.get(), int(saved_state["interval"]), 5, 600
                ),
                "backup_interval_hours": parse_int(
                    backup_interval_var.get(),
                    int(saved_state["backup_interval_hours"]),
                    1,
                    168,
                ),
                "backup_keep": parse_int(
                    backup_keep_var.get(), int(saved_state["backup_keep"]), 1, 50
                ),
            }

        def capture_draft(
            theme_override: Optional[str] = None,
            include_values: bool = True,
            toast_msg: str = "",
        ) -> Dict[str, object]:
            try:
                y_scroll = float(canvas.yview()[0])
            except (tk.TclError, IndexError, TypeError, ValueError):
                y_scroll = 0.0
            try:
                geom = (
                    window.geometry()
                    if window.winfo_width() > 200 and window.winfo_height() > 200
                    else ""
                )
            except tk.TclError:
                geom = ""
            payload: Dict[str, object] = {
                "section": active_section,
                "search": search_entry.get(),
                "scroll": y_scroll,
                "geometry": geom,
            }
            if include_values:
                payload["values"] = read_draft_values(theme_override=theme_override)
            if toast_msg:
                payload["toast"] = toast_msg
            return payload

        section_keys: Dict[str, Tuple[str, ...]] = {
            "appearance": (
                "theme", "font_scale", "background_image",
                "background_mode", "background_tint", "language",
            ),
            "charts": (
                "quality_days", "quality_mode", "chart_style_hit",
                "chart_style_acc", "chart_style_ur", "month_style_local",
                "month_style_official", "target_od",
            ),
            "accounts": (
                "player_filter", "osu_user", "osutrack_enabled",
                "osu_client_id", "osu_client_secret",
            ),
            "tracker": ("minimize_to_tray", "interval"),
            "data": ("backup_interval_hours", "backup_keep"),
        }

        def update_dirty(*_args) -> None:
            cur = read_draft_values()
            total_dirty = 0
            for sec, keys in section_keys.items():
                sec_dirty = 0
                for k in keys:
                    a, b = cur[k], saved_state[k]
                    if isinstance(a, float) or isinstance(b, float):
                        if abs(float(a) - float(b)) > 1e-6:
                            sec_dirty += 1
                    elif a != b:
                        sec_dirty += 1
                total_dirty += sec_dirty
                dot = nav_widgets.get(sec, {}).get("dot")
                if dot is not None:
                    try:
                        dot.configure(text="●" if sec_dirty else "")
                    except tk.TclError:
                        pass

            parsed_od = parse_od_or_none(target_var.get())
            try:
                if parsed_od is not None and abs(parsed_od - self.target_od) > 1e-6:
                    od_notice_lbl.configure(
                        text=f"{i18n.tr('При сохранении аккураси истории пересчитается под OD')} {parsed_od:g}"
                    )
                    if not od_notice_lbl.winfo_manager():
                        od_notice_lbl.pack(
                            anchor="w", pady=(6, 0), before=od_hint_lbl,
                        )
                elif od_notice_lbl.winfo_manager():
                    od_notice_lbl.pack_forget()
            except tk.TclError:
                pass

            has_api = bool(
                client_id_var.get().strip() and client_secret_var.get().strip()
            )
            try:
                api_status_lbl.configure(
                    text="● Ключи указаны" if has_api else "Публичная страница",
                    fg=GREEN if has_api else MUTED,
                )
            except tk.TclError:
                pass

            try:
                apply_btn.configure(
                    state="normal" if total_dirty > 0 else "disabled"
                )
                if total_dirty > 0:
                    dirty_label.configure(
                        text=f"● {i18n.tr('Несохранённых изменений:')} {total_dirty}",
                        fg=active_accent,
                    )
                else:
                    dirty_label.configure(
                        text="Все изменения сохранены", fg=MUTED,
                    )
            except tk.TclError:
                pass

        for tracked_var in (
            theme_var, font_scale_var, background_var, background_mode_var,
            tint_var, language_var, period_var, quality_mode_var,
            style_vars["hit"], style_vars["acc"], style_vars["ur"],
            month_local_var, month_official_var, target_var, player_var,
            osu_user_var, osutrack_var, client_id_var, client_secret_var,
            self.tray_var, interval_var, backup_interval_var, backup_keep_var,
        ):
            tracked_var.trace_add("write", update_dirty)

        def paint_nav() -> None:
            searching = bool(search_entry.get().strip())
            for key, parts in nav_widgets.items():
                is_active = (not searching) and (key == active_section)
                bg = SELECT_BG if is_active else CARD
                try:
                    parts["row"].configure(bg=bg)
                    parts["bar"].configure(bg=PINK if is_active else bg)
                    parts["inner"].configure(bg=bg)
                    parts["top"].configure(bg=bg)
                    parts["title"].configure(
                        bg=bg, fg=TEXT if is_active else TEXT,
                        font=(
                            ("Segoe UI Semibold", 9)
                            if is_active
                            else ("Segoe UI", 9)
                        ),
                    )
                    parts["dot"].configure(bg=bg)
                    parts["sub"].configure(bg=bg, fg=TEXT if is_active else MUTED)
                except tk.TclError:
                    pass

        def render_visible_cards(reset_scroll: bool = True) -> None:
            query = search_entry.get().strip().casefold()
            tokens = [tok for tok in query.split() if tok]
            for entry in cards_registry:
                entry["card"].pack_forget()
                entry["badge"].pack_forget()
            empty_search_card.pack_forget()

            shown = 0
            for entry in cards_registry:
                if tokens:
                    blob = str(entry["search"])
                    if all(tok in blob for tok in tokens):
                        entry["badge"].pack(side="right")
                        entry["card"].pack(fill="x", pady=(0, 10))
                        shown += 1
                else:
                    if entry["section"] == active_section:
                        entry["card"].pack(fill="x", pady=(0, 10))
                        shown += 1

            if tokens and shown == 0:
                empty_search_card.pack(fill="x", pady=(0, 10))

            if tokens:
                header_sub_label.configure(
                    text=f"{i18n.tr('Поиск')} · {i18n.tr('найдено блоков:')} {shown}"
                )
                try:
                    reset_section_btn.configure(state="disabled")
                except tk.TclError:
                    pass
            else:
                sec_title, sec_sub = section_map[active_section]
                header_sub_label.configure(
                    text=f"{i18n.tr(sec_title)} · {i18n.tr(sec_sub)}"
                )
                try:
                    reset_section_btn.configure(state="normal")
                except tk.TclError:
                    pass

            paint_nav()
            window.update_idletasks()
            sync_scroll()
            if reset_scroll:
                try:
                    canvas.yview_moveto(0.0)
                except tk.TclError:
                    pass

        nav_seq: List[str] = []
        nav_target = ["appearance", "data", "accounts", "tracker", "appearance"]

        def select_section(section_key: str) -> None:
            nonlocal active_section
            if section_key not in section_map:
                return
            nav_seq.append(section_key)
            if len(nav_seq) > len(nav_target):
                del nav_seq[:-len(nav_target)]
            if nav_seq == nav_target:
                try:
                    window.destroy()
                except tk.TclError:
                    pass
                self.root.after(10, self._activate_ui_preview_overlay)
                return
            active_section = section_key
            if search_entry.get():
                search_entry.delete(0, "end")
                sync_search_chrome()
            render_visible_cards(reset_scroll=True)

        def sync_search_chrome() -> None:
            has_text = bool(search_entry.get())
            try:
                if has_text:
                    search_placeholder.place_forget()
                    if not search_clear_btn.winfo_manager():
                        search_clear_btn.pack(side="right")
                else:
                    search_placeholder.place(relx=0, rely=0, relwidth=1, relheight=1)
                    if search_clear_btn.winfo_manager():
                        search_clear_btn.pack_forget()
            except tk.TclError:
                pass

        def clear_search(switch_to: Optional[str] = None) -> None:
            nonlocal active_section
            if switch_to and switch_to in section_map:
                active_section = switch_to
            search_entry.delete(0, "end")
            sync_search_chrome()
            render_visible_cards(reset_scroll=True)

        search_clear_btn.configure(command=clear_search)
        search_placeholder.bind(
            "<Button-1>", lambda _e: search_entry.focus_set()
        )
        search_entry.bind(
            "<FocusIn>",
            lambda _e: search_box.configure(highlightbackground=PINK),
        )
        search_entry.bind(
            "<FocusOut>",
            lambda _e: search_box.configure(highlightbackground=BORDER),
        )
        search_entry.bind(
            "<KeyRelease>",
            lambda _e: (sync_search_chrome(), render_visible_cards(reset_scroll=True)),
        )
        search_entry.bind(
            "<<Paste>>",
            lambda _e: window.after_idle(
                lambda: (sync_search_chrome(), render_visible_cards(reset_scroll=True))
            ),
        )

        for key, title, subtitle in sections_meta:
            row = tk.Frame(nav_frame, bg=CARD, cursor="hand2")
            row.pack(fill="x", pady=2)
            bar = tk.Frame(row, bg=CARD, width=3)
            bar.pack(side="left", fill="y")
            inner_nav = tk.Frame(row, bg=CARD)
            inner_nav.pack(side="left", fill="both", expand=True, padx=(9, 8), pady=7)
            top_line = tk.Frame(inner_nav, bg=CARD)
            top_line.pack(fill="x")
            title_lbl = tk.Label(
                top_line, text=title, bg=CARD, fg=TEXT,
                font=("Segoe UI", 9), anchor="w", cursor="hand2",
            )
            title_lbl.pack(side="left", fill="x", expand=True)
            dot_lbl = tk.Label(
                top_line, text="", bg=CARD, fg=active_accent,
                font=("Segoe UI", 8), cursor="hand2",
            )
            dot_lbl.pack(side="right")
            sub_lbl = tk.Label(
                inner_nav, text=subtitle, bg=CARD, fg=MUTED,
                font=("Segoe UI", 8), anchor="w", cursor="hand2",
            )
            sub_lbl.pack(fill="x", pady=(1, 0))
            nav_widgets[key] = {
                "row": row, "bar": bar, "inner": inner_nav, "top": top_line,
                "title": title_lbl, "dot": dot_lbl, "sub": sub_lbl,
            }
            all_parts = (row, bar, inner_nav, top_line, title_lbl, dot_lbl, sub_lbl)

            nav_hover_job: List[Optional[str]] = [None]

            def on_nav_enter(_e, k=key, parts=all_parts, hjob=nav_hover_job) -> None:
                if hjob[0] is not None:
                    try:
                        window.after_cancel(hjob[0])
                    except tk.TclError:
                        pass
                    hjob[0] = None
                if (not search_entry.get().strip()) and k == active_section:
                    return
                for p in parts:
                    try:
                        p.configure(bg=ROW_GROUP)
                    except tk.TclError:
                        pass

            def on_nav_leave(_e, hjob=nav_hover_job) -> None:
                if hjob[0] is not None:
                    try:
                        window.after_cancel(hjob[0])
                    except tk.TclError:
                        pass
                hjob[0] = window.after(15, paint_nav)

            for p in all_parts:
                p.bind("<Button-1>", lambda _e, k=key: select_section(k))
                p.bind("<Enter>", on_nav_enter)
                p.bind("<Leave>", on_nav_leave)

        def reset_active_section() -> None:
            if active_section == "appearance":
                font_scale_var.set("100")
                background_var.set("")
                update_bg_preview("")
                background_mode_var.set("cover")
                tint_var.set(True)
                language_var.set(
                    lang_code_to_label.get("system", i18n.tr("Системный"))
                )
                update_bg_actions()
                if str(theme_var.get()) != "system":
                    theme_var.set("system")
                    self._preview_settings_theme(
                        "system",
                        capture_draft(
                            theme_override="system",
                            toast_msg="Внешний вид сброшен по умолчанию",
                        ),
                    )
                    return
                show_toast("Внешний вид сброшен по умолчанию")
            elif active_section == "charts":
                quality_mode_var.set("days")
                period_var.set("30")
                style_vars["hit"].set("line")
                style_vars["acc"].set("line")
                style_vars["ur"].set("line")
                month_local_var.set("bar")
                month_official_var.set("bar")
                target_var.set("8")
                show_toast("Настройки графиков и OD сброшены")
            elif active_section == "accounts":
                player_var.set(i18n.tr("Все игроки"))
                osutrack_var.set(True)
                show_toast("Фильтр игрока и osu!Track сброшены")
            elif active_section == "tracker":
                self.tray_var.set(False)
                interval_var.set("20")
                show_toast("Настройки трекера сброшены")
            elif active_section == "data":
                backup_interval_var.set("24")
                backup_keep_var.set("3")
                show_toast("Параметры бэкапов сброшены")
            update_dirty()

        reset_section_btn.configure(command=reset_active_section)

        def apply_settings(close_after: bool = True) -> None:
            target = parse_od_or_none(target_var.get())
            if target is None:
                select_section("charts")
                target_box.focus_set()
                messagebox.showerror(
                    "Настройки",
                    "OD должен быть числом от 0 до 10.",
                    parent=window,
                )
                return

            draft = read_draft_values()
            days = int(draft["quality_days"])
            new_quality_mode = str(draft["quality_mode"])
            styles = {
                "hit": str(draft["chart_style_hit"]),
                "acc": str(draft["chart_style_acc"]),
                "ur": str(draft["chart_style_ur"]),
            }
            month_styles = {
                "local": str(draft["month_style_local"]),
                "official": str(draft["month_style_official"]),
            }
            new_theme = str(draft["theme"])
            new_font_scale = int(draft["font_scale"])
            new_language = str(draft["language"])
            new_background = str(draft["background_image"])
            new_background_mode = str(draft["background_mode"])
            new_tint = bool(draft["background_tint"])
            new_player = str(draft["player_filter"])
            new_interval = int(draft["interval"])
            new_backup_interval = int(draft["backup_interval_hours"])
            new_backup_keep = int(draft["backup_keep"])
            new_osu_user = str(draft["osu_user"])
            new_online_enabled = bool(draft["osutrack_enabled"])
            new_custom_url = custom_url_var.get().strip()
            new_custom_user = custom_user_var.get().strip()
            new_client_id = str(draft["osu_client_id"])
            new_client_secret = str(draft["osu_client_secret"])

            language_changed = new_language != self.config.language
            appearance_changed = (
                new_theme != self.config.theme
                or new_font_scale != int(self.config.font_scale)
                or language_changed
                or bool(new_background) != bool(self.config.background_image)
            )
            if language_changed:
                i18n.load_language(resolve_language(new_language))

            background_changed = (
                new_background != self.config.background_image
                or new_background_mode != self.config.background_mode
            )
            tint_changed = new_tint != bool(
                getattr(self.config, "background_tint", True)
            )
            player_changed = new_player != self.player_filter
            target_changed = abs(target - self.target_od) > 1e-9
            interval_changed = new_interval != int(self.config.interval)
            nick_changed = new_osu_user != self.osu_user
            custom_changed = (
                new_custom_url != self.config.custom_server_url
                or new_custom_user != self.config.custom_server_user
            )
            client_changed = (
                new_client_id != self.config.osu_client_id
                or new_client_secret != self.config.osu_client_secret
            )
            online_changed = (
                nick_changed
                or custom_changed
                or client_changed
                or new_online_enabled != bool(self.config.osutrack_enabled)
            )

            self.target_od = target
            if hasattr(self, "quality_od_var"):
                self.quality_od_var.set(f"{target:g}")
            self.quality_days = days
            self.quality_mode = new_quality_mode
            if hasattr(self, "quality_period_var"):
                self.quality_period_var.set(str(days))
            self.chart_styles = styles
            self.month_styles = month_styles
            self.player_filter = new_player
            self.osu_user = new_osu_user
            self.config.target_od = target
            self.config.quality_days = days
            self.config.quality_mode = new_quality_mode
            self.config.chart_style_hit = styles["hit"]
            self.config.chart_style_acc = styles["acc"]
            self.config.chart_style_ur = styles["ur"]
            self.config.month_style_local = month_styles["local"]
            self.config.month_style_official = month_styles["official"]
            self.config.theme = new_theme
            self.config.font_scale = new_font_scale
            self.config.language = new_language
            self.config.background_image = new_background
            self.config.background_mode = new_background_mode
            self.config.background_tint = new_tint
            self.config.minimize_to_tray = bool(self.tray_var.get())
            self.config.player_filter = new_player
            self.config.osu_user = new_osu_user
            self.config.custom_server_url = new_custom_url
            self.config.custom_server_user = new_custom_user
            self.config.osu_client_id = new_client_id
            self.config.osu_client_secret = new_client_secret
            self.config.osutrack_enabled = new_online_enabled
            self.config.interval = new_interval
            self.config.backup_interval_hours = new_backup_interval
            self.config.backup_keep = new_backup_keep
            try:
                save_config(self.config_path, self.config)
            except OSError as exc:
                messagebox.showwarning(
                    "Настройки",
                    f"Настройки применены, но не сохранились:\n{exc}",
                    parent=window,
                )
            self.db.set_meta("target_od", f"{target:g}")
            self.db.set_player_filter(new_player)

            if target_changed:
                self._set_status(f"Пересчитываю аккураси при OD {target:g}…")
                self.root.update_idletasks()
                self.db.reset_accuracy_od8()
                count = self.db.backfill_od8(target)
                self._set_status(
                    f"Аккураси при OD {target:g} пересчитана: {fmt_int(count)} игр"
                )
            if player_changed:
                self._start_worker()
                self._reset_profile_visuals()
                self._refresh_profile_target()
                if new_player:
                    self._set_status(f"Показываю только игрока: {new_player}")
                else:
                    self._set_status("Показываю всех игроков")
            elif interval_changed:
                self._start_worker()
                self._set_status(
                    f"Период опроса scores.db: {new_interval} с"
                )
            if online_changed:
                self.db.set_meta("osu_profile_day", "")
                self.db.set_meta("osutrack_update_day", "")
                self._profile_fetch_user = ""
                if nick_changed or custom_changed or client_changed:
                    self._reset_profile_visuals()
                    self._load_profile()
                self._start_online()
                if nick_changed or custom_changed or client_changed:
                    self._request_online()
            if not self.config.minimize_to_tray and self.tray_icon is not None:
                try:
                    self.tray_icon.stop()
                except Exception:
                    pass
                self.tray_icon = None
            if not appearance_changed and (background_changed or tint_changed):
                self._refresh_app_background()

            if close_after:
                self._settings_window = None
                self._settings_canvas = None
                self._settings_path_refresh = None
                self._settings_draft = None
                self._settings_theme_base = None
                self._settings_preview_theme = None
                self._settings_return_after_bg = False
                if appearance_changed:
                    try:
                        window.destroy()
                    except tk.TclError:
                        pass
                    self._rebuild_ui()
                    return
                try:
                    window.destroy()
                except tk.TclError:
                    pass
                self._refresh_all()
                return

            self._settings_theme_base = new_theme
            self._settings_preview_theme = None
            saved_state.update(draft)
            if appearance_changed:
                self._settings_draft = capture_draft(
                    include_values=False, toast_msg="Изменения применены"
                )
                self._settings_window = None
                self._settings_canvas = None
                self._settings_path_refresh = None
                try:
                    window.destroy()
                except tk.TclError:
                    pass
                self._rebuild_ui()
                self.root.after(40, self._reopen_settings)
                return
            self._refresh_all()
            update_active_summary()
            update_dirty()
            show_toast("Изменения применены")

        def close_settings() -> None:
            base = self._settings_theme_base
            preview = self.config.theme
            self._settings_window = None
            self._settings_canvas = None
            self._settings_path_refresh = None
            self._settings_draft = None
            self._settings_theme_base = None
            self._settings_preview_theme = None
            self._settings_return_after_bg = False
            try:
                window.destroy()
            except tk.TclError:
                pass
            if base is not None and preview != base:
                self.config.theme = base
                self._rebuild_ui()

        save_btn.configure(command=lambda: apply_settings(close_after=True))
        apply_btn.configure(command=lambda: apply_settings(close_after=False))
        cancel_btn.configure(command=close_settings)
        window.protocol("WM_DELETE_WINDOW", close_settings)

        def on_escape(_event=None) -> str:
            if account_form.winfo_manager():
                hide_account_form()
                return "break"
            if search_entry.get():
                clear_search()
                return "break"
            close_settings()
            return "break"

        def on_ctrl_key(event) -> Optional[str]:
            code = getattr(event, "keycode", 0)
            if code == 83:
                apply_settings(close_after=True)
                return "break"
            if code == 70:
                search_entry.focus_set()
                search_entry.select_range(0, "end")
                return "break"
            if 49 <= code <= 53:
                select_section(sections_meta[code - 49][0])
                return "break"
            return None

        window.bind("<Escape>", on_escape)
        window.bind("<Control-KeyPress>", on_ctrl_key)

        def bind_wheel_guard(widget) -> None:
            for child in widget.winfo_children():
                if isinstance(
                    child,
                    (
                        ttk.Combobox, ttk.Spinbox,
                        tk.Spinbox, ttk.Scale, tk.Scale,
                    ),
                ):
                    child.bind("<MouseWheel>", scroll_canvas, add="+")
                bind_wheel_guard(child)

        bind_wheel_guard(window)

        if initial_search:
            search_entry.insert(0, initial_search)
        sync_search_chrome()
        render_visible_cards(reset_scroll=False)
        update_dirty()

        if isinstance(restore, dict):
            geom = str(restore.get("geometry") or "")
            if geom:
                try:
                    window.geometry(geom)
                except tk.TclError:
                    pass
            try:
                window.update_idletasks()
                sync_scroll()
                canvas.yview_moveto(float(restore.get("scroll") or 0.0))
            except (tk.TclError, TypeError, ValueError):
                pass
            toast_msg = str(restore.get("toast") or "")
            if toast_msg:
                window.after(80, lambda m=toast_msg: show_toast(m))
        try:
            window.update_idletasks()
        except tk.TclError:
            pass
        append_log(LOG_PATH, f"Окно «Настройки» открыто за {time.perf_counter() - t0:.4f} с")

    def _import_csv(self, parent=None) -> None:
        owner = self._dialog_parent(parent)
        path = filedialog.askopenfilename(
            parent=owner,
            title=i18n.tr("Импорт CSV"),
            filetypes=[
                ("CSV (Excel)", "*.csv"),
                (i18n.tr("Все файлы"), "*.*"),
            ],
        )
        if not path:
            return
        self.db.backup_to(
            BACKUP_DIR, keep=self.config.backup_keep
        )
        try:
            with open(path, "r", encoding="utf-8-sig", newline="") as handle:
                sample = handle.read(4096)
                handle.seek(0)
                delimiter = ";" if ";" in sample else ","
                reader = csv.DictReader(handle, delimiter=delimiter)
                source_rows = list(reader)
        except OSError as exc:
            messagebox.showerror(
                "Импорт CSV", f"Не удалось открыть файл:\n{exc}",
                parent=owner,
            )
            return

        if not source_rows:
            messagebox.showinfo(
                "Импорт CSV", "В файле нет строк.", parent=owner
            )
            return

        header_map = {
            "дата": "date", "date": "date",
            "время": "time", "time": "time",
            "исполнитель": "artist", "artist": "artist",
            "название": "title", "title": "title",
            "сложность": "diff", "difficulty": "diff",
            "режим": "mode", "mode": "mode",
            "моды": "mods", "mods": "mods",
            "счёт": "score", "score": "score",
            "аккураси %": "accuracy", "accuracy %": "accuracy",
            "попадания %": "hit_rate", "hits %": "hit_rate",
            "комбо": "combo", "combo": "combo",
            "300": "c300", "100": "c100", "50": "c50",
            "промахи": "miss", "misses": "miss", "miss": "miss",
            "ur": "ur", "pp": "pp",
            "завершена": "completed", "completed": "completed",
            "слайдер-брейки": "slider_breaks",
            "slider breaks": "slider_breaks",
            "ранние": "early_hits", "early": "early_hits",
            "поздние": "late_hits", "late": "late_hits",
            "скин": "skin", "skin": "skin",
            "игрок": "player", "player": "player",
            "online score id": "online_score_id",
            "md5": "md5",
        }

        def mapped_row(raw: Dict[str, object]) -> Dict[str, object]:
            result: Dict[str, object] = {}
            for key, value in raw.items():
                name = str(key or "").strip().casefold()
                if not name:
                    continue
                if name.startswith("аккураси ≈od") or name.startswith(
                    "accuracy ≈od"
                ):
                    result["accuracy_od8"] = value
                    continue
                field = header_map.get(name)
                if field:
                    result[field] = value
            return result

        def number(value: object) -> Optional[float]:
            text = str(value if value is not None else "").strip()
            text = (
                text.replace(" ", "").replace("%", "")
                .replace("≈", "").replace(",", ".")
            )
            if not text or text == "—":
                return None
            try:
                return float(text)
            except ValueError:
                return None

        def integer(value: object, default: int = 0) -> int:
            parsed = number(value)
            return int(round(parsed)) if parsed is not None else default

        def parse_moment(
            date_text: object, time_text: object
        ) -> Optional[datetime]:
            date_raw = str(date_text or "").strip()
            if not date_raw:
                return None
            moment = None
            for fmt in ("%d.%m.%Y", "%Y-%m-%d", "%d.%m.%y"):
                try:
                    moment = datetime.strptime(date_raw, fmt)
                    break
                except ValueError:
                    continue
            if moment is None:
                return None
            time_raw = str(time_text or "").strip()
            if time_raw:
                for fmt in ("%H:%M:%S", "%H:%M"):
                    try:
                        clock = datetime.strptime(time_raw, fmt)
                        return moment.replace(
                            hour=clock.hour,
                            minute=clock.minute,
                            second=clock.second,
                        )
                    except ValueError:
                        continue
            return moment

        def parse_mode(value: object) -> int:
            raw = str(value or "").strip().casefold()
            if raw in ("osu!", "osu", "standard"):
                return 0
            if raw == "taiko":
                return 1
            if raw in ("catch", "fruits", "ctb"):
                return 2
            if raw == "mania":
                return 3
            parsed = number(value)
            return int(parsed) if parsed is not None else 0

        def parse_completed(value: object) -> bool:
            raw = str(value or "").strip().casefold()
            if raw in (
                "1", "true", "yes", "completed", "завершена", "да"
            ):
                return True
            return False

        imported = 0
        skipped = 0
        with self.db.conn:
            for index, raw in enumerate(source_rows):
                row = mapped_row(raw)
                md5 = str(row.get("md5") or "").strip().lower()
                moment = parse_moment(row.get("date"), row.get("time"))
                if not md5 or moment is None:
                    skipped += 1
                    continue
                score = integer(row.get("score"))
                if score <= 0:
                    skipped += 1
                    continue
                played_at = moment.strftime("%Y-%m-%d %H:%M:%S")
                day = moment.strftime("%Y-%m-%d")
                ticks = int(
                    (moment - datetime(1, 1, 1)).total_seconds() * 10_000_000
                ) + (score % 1_000_000)
                artist = clean_text(row.get("artist"))
                title = clean_text(row.get("title"))
                diff = clean_text(row.get("diff"))
                mode = parse_mode(row.get("mode"))
                self.db.conn.execute(
                    "INSERT OR IGNORE INTO beatmaps "
                    "(md5, artist, title, diff, mode) VALUES (?, ?, ?, ?, ?)",
                    (md5, artist, title, diff, mode),
                )
                accuracy = number(row.get("accuracy"))
                hit_rate = number(row.get("hit_rate"))
                accuracy_od8 = number(row.get("accuracy_od8"))
                ur = number(row.get("ur"))
                pp = number(row.get("pp"))
                completed = parse_completed(row.get("completed"))
                player = (
                    clean_text(row.get("player")) or self.player_filter
                )
                existing = self.db.conn.execute(
                    "SELECT 1 FROM plays WHERE md5=? "
                    "AND substr(played_at, 1, 16)=substr(?, 1, 16) "
                    "AND score=? AND player=? LIMIT 1",
                    (md5, played_at, score, player),
                ).fetchone()
                if existing is not None:
                    skipped += 1
                    continue
                cursor = self.db.conn.execute(
                    """INSERT OR IGNORE INTO plays (
                           md5, ticks, played_at, day, score, mods, mode,
                           c300, c100, c50, geki, katu, miss, combo,
                           player, skin, duration_ms, accuracy, hit_rate,
                           accuracy_od8, ur, pp, pp_checked, completed,
                           end_reason, source, score_ticks, online_score_id,
                           slider_breaks, early_hits, late_hits
                       ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 0, 0, ?, ?,
                                 ?, ?, 0, ?, ?, ?, ?, ?, ?, ?, ?, 'csv', NULL,
                                 ?, ?, ?, ?)""",
                    (
                        md5, ticks, played_at, day, score,
                        mods_from_text(row.get("mods")), mode,
                        integer(row.get("c300")), integer(row.get("c100")),
                        integer(row.get("c50")), integer(row.get("miss")),
                        integer(row.get("combo")), player,
                        clean_text(row.get("skin")), accuracy, hit_rate,
                        accuracy_od8, ur, pp, 1 if pp is not None else 0,
                        1 if completed else 0,
                        "completed" if completed else "csv",
                        integer(row.get("online_score_id")),
                        integer(row.get("slider_breaks")),
                        integer(row.get("early_hits")),
                        integer(row.get("late_hits")),
                    ),
                )
                if cursor.rowcount:
                    imported += 1
                else:
                    skipped += 1

        self._refresh_all()
        self._ensure_pp_worker()
        messagebox.showinfo(
            "Импорт CSV",
            f"{i18n.tr('Импортировано: ')}{imported}\n"
            f"{i18n.tr('Пропущено: ')}{skipped}",
            parent=self.root,
        )

    def _export_csv(self, parent=None) -> None:
        owner = self._dialog_parent(parent)
        rows = self.db.export_rows()
        if not rows:
            messagebox.showinfo(
                "Экспорт", "Пока нечего экспортировать — нет записей.", parent=owner
            )
            return

        initial = f"osu_play_log_{date.today().isoformat()}.csv"
        path = filedialog.asksaveasfilename(
            parent=owner,
            title=i18n.tr("Сохранить историю в CSV"),
            initialfile=initial,
            defaultextension=".csv",
            filetypes=[
                ("CSV (Excel)", "*.csv"),
                (i18n.tr("Все файлы"), "*.*"),
            ],
        )
        if not path:
            return

        try:
            with open(path, "w", encoding="utf-8-sig", newline="") as handle:
                writer = csv.writer(handle, delimiter=";")
                headers = [
                    "Дата", "Время", "Исполнитель", "Название", "Сложность",
                    "Режим", "Моды", "Счёт", "Аккураси %",
                    i18n.tr("Аккураси") + f" ≈OD{self.target_od:g} %",
                    "Попадания %", "Комбо", "300", "100", "50", "Промахи",
                    "UR", "PP", "Завершена", "Слайдер-брейки", "Ранние",
                    "Поздние", "Скин", "Игрок", "Online score ID", "MD5",
                ]
                writer.writerow([i18n.tr(header) for header in headers])
                for row in rows:
                    played_at = str(row["played_at"])
                    day_part, _, time_part = played_at.partition(" ")
                    writer.writerow([
                        day_part,
                        time_part,
                        clean_text(row["artist"]),
                        clean_text(row["title"]),
                        clean_text(row["diff"]),
                        MODE_NAMES.get(int(row["mode"]), str(row["mode"])),
                        mods_to_str(int(row["mods"])),
                        int(row["score"]),
                        row["accuracy"] if row["accuracy"] is not None else "",
                        row["accuracy_od8"] if row["accuracy_od8"] is not None else "",
                        row["hit_rate"] if row["hit_rate"] is not None else "",
                        int(row["combo"]),
                        int(row["c300"]),
                        int(row["c100"]),
                        int(row["c50"]),
                        int(row["miss"]),
                        row["ur"] if row["ur"] is not None else "",
                        row["pp"] if row["pp"] is not None else "",
                        "1" if int(row["completed"]) else "0",
                        int(row["slider_breaks"]),
                        int(row["early_hits"]),
                        int(row["late_hits"]),
                        row["skin"],
                        row["player"],
                        int(row["online_score_id"] or 0),
                        row["md5"],
                    ])
        except OSError as exc:
            messagebox.showerror("Экспорт", f"Не удалось сохранить файл:\n{exc}", parent=self.root)
            return

        messagebox.showinfo(
            "Экспорт",
            f"Сохранено {fmt_int(len(rows))} записей:\n{path}",
            parent=self.root,
        )

    def _autostart_state(self) -> bool:
        try:
            return autostart_enabled()
        except Exception:
            return False

    def _toggle_autostart(self) -> None:
        enabled = bool(self.autostart_var.get())
        try:
            set_autostart(enabled)
        except Exception as exc:
            self.autostart_var.set(not enabled)
            messagebox.showerror(
                "Автозапуск",
                f"Не удалось изменить автозапуск:\n{exc}",
                parent=self.root,
            )
            return

        if enabled:
            self._set_status(
                "Фоновая запись включена — результаты, UR и незавершённые попытки "
                "будут собираться после следующего входа в Windows"
            )
            append_log(LOG_PATH, "Автозапуск включён")
        else:
            self._set_status("Фоновая запись при входе в Windows выключена")
            append_log(LOG_PATH, "Автозапуск выключен")

    def _db_size_text(self) -> str:
        try:
            size = self.db.total_size()
        except Exception:
            size = 0
        return f"База данных: {size / 1048576:.1f} МБ"

    def _backup_due(self) -> bool:
        interval = max(
            1, int(self.config.backup_interval_hours or 24)
        ) * 3600
        try:
            backups = list(BACKUP_DIR.glob("play_log-*.db"))
            if not backups:
                return True
            newest = max(path.stat().st_mtime for path in backups)
            return time.time() - newest >= interval
        except OSError:
            return True

    def _backup_now(self, force: bool = False) -> Optional[Path]:
        if not force and not self._backup_due():
            return None
        keep = max(1, min(50, int(self.config.backup_keep or 3)))
        path = self.db.backup_to(BACKUP_DIR, keep=keep)
        if path is not None:
            append_log(LOG_PATH, f"Бэкап: {path.name}")
        return path

    def _backup_tick(self) -> None:
        try:
            self._backup_now()
        finally:
            try:
                self.root.after(15 * 60 * 1000, self._backup_tick)
            except tk.TclError:
                pass

    def _open_backup_dir(self) -> None:
        try:
            BACKUP_DIR.mkdir(parents=True, exist_ok=True)
            os.startfile(str(BACKUP_DIR))
        except OSError as exc:
            messagebox.showerror(
                "Бэкапы", f"Не удалось открыть папку:\n{exc}",
                parent=self.root,
            )

    def _recalculate_pp(self) -> None:
        if not PP_AVAILABLE or not self.osu_dir:
            return
        self.db.backup_to(
            BACKUP_DIR, keep=self.config.backup_keep
        )
        self._stop_pp_worker()
        with self.db.conn:
            self.db.conn.execute(
                "UPDATE plays SET pp=NULL, pp_checked=0 WHERE mode=0"
            )
            self.db.conn.execute(
                "UPDATE plays SET pp_checked=1 "
                "WHERE mode=0 AND ((mods & 128) != 0 OR (mods & 8192) != 0)"
            )
            self.db.conn.execute(
                "UPDATE plays SET pp_checked=1 "
                "WHERE mode=0 AND source LIKE 'replay%' AND completed=0"
            )
        self.db.set_meta("pp_formula_version", PP_FORMULA_VERSION)
        self.db.set_meta("pp_official_day", "")
        self._set_status("Пересчитываю PP…")
        self._ensure_pp_worker()

    def _compact_database(self, variable=None) -> None:
        self.db.backup_to(
            BACKUP_DIR, keep=self.config.backup_keep
        )
        before = self.db.total_size()
        self._set_status("Сжимаю базу данных…")
        try:
            self.root.update_idletasks()
        except tk.TclError:
            pass
        after = self.db.compact()
        if variable is not None:
            variable.set(
                f"База данных: {after / 1048576:.1f} МБ "
                f"(было {before / 1048576:.1f})"
            )
        if after < before:
            self._set_status(
                f"База сжата: {before / 1048576:.1f} → "
                f"{after / 1048576:.1f} МБ"
            )
        else:
            self._set_status(
                "База уже минимальна или занята трекером — попробуй позже"
            )

    def _open_data_dir(self) -> None:
        try:
            os.startfile(str(APP_DIR))
        except OSError as exc:
            messagebox.showerror(
                "Папка программы", f"Не удалось открыть папку:\n{exc}",
                parent=self._dialog_parent(),
            )

    def _open_themes_dir(self) -> None:
        target = APP_DIR / "themes"
        try:
            target.mkdir(parents=True, exist_ok=True)
            os.startfile(str(target))
        except OSError as exc:
            messagebox.showerror(
                "Темы", f"Не удалось открыть папку тем:\n{exc}",
                parent=self._dialog_parent(),
            )

    def _open_log_file(self) -> None:
        target = LOG_PATH if LOG_PATH.is_file() else LOG_DIR
        try:
            LOG_DIR.mkdir(parents=True, exist_ok=True)
            os.startfile(str(target))
        except OSError as exc:
            messagebox.showerror(
                "Журнал", f"Не удалось открыть журнал:\n{exc}",
                parent=self._dialog_parent(),
            )

    def _open_logs_dir(self) -> None:
        try:
            LOG_DIR.mkdir(parents=True, exist_ok=True)
            os.startfile(str(LOG_DIR))
        except OSError as exc:
            messagebox.showerror(
                "Журнал", f"Не удалось открыть папку логов:\n{exc}",
                parent=self._dialog_parent(),
            )

    def _open_cache_dir(self) -> None:
        try:
            CACHE_DIR.mkdir(parents=True, exist_ok=True)
            os.startfile(str(CACHE_DIR))
        except OSError as exc:
            messagebox.showerror(
                "Кэш картинок", f"Не удалось открыть папку кэша:\n{exc}",
                parent=self._dialog_parent(),
            )

    def _cache_size_text(self) -> str:
        total = 0
        count = 0
        if CACHE_DIR.is_dir():
            try:
                for path in CACHE_DIR.rglob("*"):
                    if path.is_file():
                        count += 1
                        try:
                            total += path.stat().st_size
                        except OSError:
                            pass
            except OSError:
                pass
        return (
            f"{i18n.tr('Кэш картинок (cache):')} {total / 1048576:.2f} "
            f"{i18n.tr('МБ')} · {fmt_int(count)} "
            f"{i18n.tr(plural(count, 'файл', 'файла', 'файлов'))}"
        )

    def _clear_image_cache(self) -> int:
        removed = 0
        if CACHE_DIR.is_dir():
            for path in list(CACHE_DIR.rglob("*")):
                if path.is_file():
                    try:
                        path.unlink()
                        removed += 1
                    except OSError:
                        pass
        for key in ("avatar_cache_url", "cover_cache_url"):
            try:
                self.db.set_meta(key, "")
            except Exception:
                pass
        self._reset_profile_visuals()
        append_log(LOG_PATH, f"Кэш картинок очищен ({removed} файлов)")
        return removed

    def _open_translation_file(self) -> None:
        path = i18n.language_path("ru")
        if getattr(sys, "frozen", False):
            target = APP_DIR / "lang" / "ru" / "ru.json"
            try:
                target.parent.mkdir(parents=True, exist_ok=True)
                if not target.is_file():
                    shutil.copy2(path, target)
                path = target
            except OSError:
                pass
        try:
            os.startfile(str(path))
        except OSError as exc:
            messagebox.showerror(
                "Переводы",
                f"Не удалось открыть файл:\n{path}\n\n{exc}",
                parent=self.root,
            )

    def _set_status(self, text: str, error: bool = False) -> None:
        text = i18n.tr(text)
        self.status_var.set(text)
        try:
            self.status_label.configure(fg=ERROR if error else MUTED)
        except tk.TclError:
            pass
        title_text = str(text or "").strip()
        if len(title_text) > 90:
            title_text = title_text[:87] + "…"
        try:
            base_title = f"{APP_NAME} v{APP_VERSION}"
            self.root.title(
                f"{base_title} — {title_text}" if title_text else base_title
            )
        except tk.TclError:
            pass


    def _clear_text_selection(self, widget) -> None:
        try:
            widget.selection_clear()
        except tk.TclError:
            pass

    def _on_root_click(self, event) -> None:
        """Убирает каретку/выделение из полей, если кликнули мимо."""
        text_inputs = (
            "TEntry", "Entry", "TCombobox", "TSpinbox", "Spinbox",
            "Text", "Listbox",
        )
        try:
            focus = self.root.focus_get()
            widget = event.widget
            if focus is None or focus is widget:
                return
            focus_class = focus.winfo_class()
            widget_class = widget.winfo_class()
        except (tk.TclError, AttributeError):
            return
        if focus_class in text_inputs:
            self._clear_text_selection(focus)
        if widget_class in text_inputs:
            return

    def _on_root_focus_out(self, event) -> None:
        try:
            if event.widget.winfo_class() in (
                "TEntry", "Entry", "TCombobox", "TSpinbox", "Spinbox",
                "Text", "Listbox",
            ):
                self._clear_text_selection(event.widget)
        except (tk.TclError, AttributeError):
            pass

    def _tray_live_status_text(self) -> str:
        if not self.osu_dir:
            return i18n.tr("Мониторинг osu!: нет папки osu!")
        if self.session_monitor is not None and self.session_monitor.is_alive():
            return i18n.tr("Мониторинг osu!: работает")
        return i18n.tr("Мониторинг osu!: подключение…")

    def _hide_to_tray(self) -> bool:
        if self.osu_dir and (
            self.session_monitor is None or not self.session_monitor.is_alive()
        ):
            self._start_live()
        if self.tray_icon is not None:
            self.root.withdraw()
            return True
        try:
            import pystray
        except Exception as exc:
            append_log(LOG_PATH, f"Трей недоступен: {exc}")
            return False
        try:
            from PIL import Image, ImageDraw

            if AVATAR_CACHE.is_file():
                try:
                    image = Image.open(AVATAR_CACHE).convert("RGBA")
                    image = image.resize((64, 64), Image.LANCZOS)
                except OSError:
                    image = None
            else:
                image = None
            if image is None:
                image = Image.new("RGBA", (64, 64), (0, 0, 0, 0))
                draw = ImageDraw.Draw(image)
                draw.ellipse((2, 2, 62, 62), fill="#ff66aa")
                draw.text((32, 32), "osu!", fill="#ffffff", anchor="mm")

            menu = pystray.Menu(
                pystray.MenuItem(
                    i18n.tr("Открыть"),
                    lambda *args: self.out_queue.put(("tray_show", None)),
                    default=True,
                ),
                pystray.MenuItem(
                    lambda _item: self._tray_live_status_text(),
                    None,
                    enabled=False,
                ),
                pystray.Menu.SEPARATOR,
                pystray.MenuItem(
                    i18n.tr("Выход"),
                    lambda *args: self.out_queue.put(("tray_quit", None)),
                ),
            )
            icon = pystray.Icon(
                "osu-play-log", image, APP_NAME, menu
            )
            icon.run_detached()
            self.tray_icon = icon
        except Exception as exc:
            append_log(LOG_PATH, f"Не удалось создать трей: {exc}")
            return False
        self.root.withdraw()
        return True

    def _show_from_tray(self) -> None:
        try:
            self.root.deiconify()
            self.root.state("normal")
            self.root.lift()
            self.root.focus_force()
            self.root.attributes("-topmost", True)
            self.root.after(
                250, lambda: self.root.attributes("-topmost", False)
            )
        except tk.TclError:
            pass

    def _quit_app(self) -> None:
        if self.tray_icon is not None:
            try:
                self.tray_icon.stop()
            except Exception:
                pass
            self.tray_icon = None
        self._stop_worker()
        self._stop_live()
        self._stop_pp_worker()
        self._stop_online()
        self.config.player_filter = self.player_filter
        self.config.osu_user = self.osu_user
        try:
            save_config(self.config_path, self.config)
        except OSError:
            pass
        try:
            self.db.close()
        finally:
            self.root.destroy()

    def _activate_ui_preview_overlay(self) -> None:
        existing = getattr(self, "_ui_preview_overlay", None)
        if existing is not None:
            try:
                if existing.winfo_exists():
                    existing.lift()
                    return
            except tk.TclError:
                pass
        try:
            import base64
            import io
            from PIL import Image, ImageTk
            raw = base64.b64decode(UI_PREVIEW_B64)
            src_img = Image.open(io.BytesIO(raw)).convert("RGB")
        except Exception:
            return
        overlay = tk.Label(self.root, bg="#000000", bd=0, highlightthickness=0)
        self._ui_preview_overlay = overlay
        self._ui_preview_src = src_img
        self._ui_preview_photo = None
        self._ui_preview_size = (0, 0)

        def render_overlay(_e=None) -> None:
            try:
                w = self.root.winfo_width()
                h = self.root.winfo_height()
            except tk.TclError:
                return
            if w < 10 or h < 10:
                return
            if (w, h) == self._ui_preview_size:
                return
            self._ui_preview_size = (w, h)
            try:
                resized = self._ui_preview_src.resize((w, h), Image.Resampling.LANCZOS)
                photo = ImageTk.PhotoImage(resized)
            except Exception:
                return
            self._ui_preview_photo = photo
            try:
                overlay.configure(image=photo)
            except tk.TclError:
                pass

        overlay.place(x=0, y=0, relwidth=1.0, relheight=1.0)
        overlay.lift()
        overlay.bind("<Configure>", render_overlay)
        for seq in ("<Button-1>", "<Button-2>", "<Button-3>", "<Double-Button-1>", "<Escape>"):
            overlay.bind(seq, lambda _e: "break")
        self.root.bind("<Escape>", lambda _e: "break")
        self.root.update_idletasks()
        render_overlay()
        try:
            overlay.focus_set()
        except tk.TclError:
            pass

    def _on_close(self) -> None:
        if bool(self.config.minimize_to_tray):
            if self._hide_to_tray():
                return
        self._quit_app()


def _print_report(db: PlayDB, osu_dir: str) -> None:
    summary = db.summary()
    print(APP_NAME)
    print(f"Папка osu!: {osu_dir}")
    player_filter = db.get_player_filter()
    if player_filter:
        print(f"Игрок: {player_filter}")
    active_days = int(summary["active_days"])
    print(
        f"Всего: {fmt_int(summary['total'])} игр · "
        f"{fmt_int(active_days)} {plural(active_days, 'день', 'дня', 'дней')} · "
        f"{fmt_int(summary['unique_maps'])} карт"
    )
    if summary.get("avg_accuracy") is not None:
        metrics_line = (
            f"Средняя аккураси: {float(summary['avg_accuracy']):.2f}% · "
            f"попадания: {float(summary['avg_hit_rate']):.2f}%"
        )
        if summary.get("avg_accuracy_od8") is not None:
            target_label = db.get_meta("target_od", "8") or "8"
            metrics_line += (
                f" · ≈ OD {target_label}: "
                f"{float(summary['avg_accuracy_od8']):.2f}%"
            )
        if summary.get("avg_ur") is not None:
            metrics_line += f" · UR: {float(summary['avg_ur']):.1f}"
        if summary.get("best_pp") is not None:
            metrics_line += f" · лучший PP: {float(summary['best_pp']):.1f}"
        print(metrics_line)
    today_plays = int(summary["today"])
    today_line = (
        f"Сегодня: {fmt_int(today_plays)} "
        f"{plural(today_plays, 'игра', 'игры', 'игр')}"
    )
    if summary.get("today_failed"):
        today_line += f" (незавершённых: {summary['today_failed']})"
    if summary.get("today_accuracy") is not None:
        today_line += f" · аккураси {float(summary['today_accuracy']):.1f}%"
    if summary.get("today_ur") is not None:
        today_line += f" · UR {float(summary['today_ur']):.1f}"
    print(today_line)
    print()

    print("Последние 14 дней:")
    for row in db.days()[:14]:
        plays = int(row["plays"])
        maps = int(row["maps"])
        failed = int(row["failed"] or 0)
        tail = ""
        if row["avg_accuracy"] is not None:
            tail += f"  acc {float(row['avg_accuracy']):.1f}%"
        if row["avg_hit_rate"] is not None:
            tail += f"  hit {float(row['avg_hit_rate']):.1f}%"
        if row["avg_ur"] is not None:
            tail += f"  UR {float(row['avg_ur']):.0f}"
        if row["best_pp"] is not None:
            tail += f"  PP {float(row['best_pp']):.0f}"
        if failed:
            tail += f"  ✕{failed}"
        print(
            f"  {format_day_short(row['day'], True):<16} "
            f"{fmt_int(plays):>6} {plural(plays, 'игра', 'игры', 'игр'):<4}   "
            f"{fmt_int(maps):>4} {plural(maps, 'карта', 'карты', 'карт'):<5}"
            f"{tail}"
        )

    print()
    print("Топ-10 карт:")
    for index, row in enumerate(db.top_maps(10), start=1):
        artist = clean_text(row["artist"]) or "?"
        title = clean_text(row["title"]) or "?"
        diff = clean_text(row["diff"])
        suffix = f" [{diff}]" if diff else ""
        plays = int(row["plays"])
        pp = row["best_pp"]
        if pp is not None:
            mark = "" if int(row["ranked_status"] or 0) in (4, 5) else "≈"
            pp_text = f", PP {mark}{float(pp):.0f}"
        else:
            pp_text = ""
        print(
            f"  {index:>2}. {artist} — {title}{suffix}  —  "
            f"{fmt_int(plays)} {plural(plays, 'игра', 'игры', 'игр')}{pp_text}"
        )


def run_headless(
    osu_dir: str,
    db_path: Path,
    interval: int,
    target_od: float = 8.0,
    player_filter: str = "",
    online_user: str = "",
    online_enabled: bool = True,
    client_id: str = "",
    client_secret: str = "",
) -> int:
    if os.name == "nt":
        import ctypes

        global _TRACKER_MUTEX
        kernel32 = ctypes.windll.kernel32
        _TRACKER_MUTEX = kernel32.CreateMutexW(
            None, False, "Local\\OsuPlayLogTracker"
        )
        already_running = kernel32.GetLastError() == 183
        if already_running:
            append_log(LOG_PATH, "Фоновый трекер уже запущен — выхожу")
            return 0
        if _gui_mutex_exists():
            append_log(LOG_PATH, f"GUI {APP_NAME} уже открыт — фон не нужен")
            return 0
    else:
        _TRACKER_MUTEX = None

    append_log(LOG_PATH, f"Фоновый трекер запущен: {osu_dir} -> {db_path}")
    db: Optional[PlayDB] = None
    online_worker: Optional[OnlineWorker] = None
    session_monitor = SessionMonitor(db_path, osu_dir=Path(osu_dir), log_path=LOG_PATH)
    live_started = session_monitor.start()
    if not live_started:
        append_log(LOG_PATH, "Live-трекер уже запущен другим процессом")
    last_error = ""
    last_error_at = 0.0
    try:
        db = PlayDB(db_path)
        try:
            old_meta = db.get_meta("target_od", "")
            old_target = float(old_meta) if old_meta else 8.0
        except (TypeError, ValueError):
            old_target = 8.0
        db.set_meta("target_od", f"{target_od:g}")
        db.set_meta("local_player", db.most_common_player())
        db.set_player_filter(player_filter)
        if abs(old_target - target_od) > 1e-9:
            db.reset_accuracy_od8()
        worker_user = online_user or db.most_common_player()
        if worker_user:
            online_worker = OnlineWorker(
                db_path,
                worker_user,
                client_id=client_id,
                client_secret=client_secret,
                sync_osutrack=bool(online_enabled),
                on_event=lambda kind, payload: append_log(
                    LOG_PATH, f"Онлайн ({kind}): {payload}"
                ),
                log_path=LOG_PATH,
            )
            online_worker.start()
        next_sync = 0.0
        while True:
            if _gui_mutex_exists():
                append_log(LOG_PATH, f"GUI {APP_NAME} открыт — фон останавливается")
                break
            now = time.time()
            if now >= next_sync:
                try:
                    result = sync_once(db, osu_dir)
                    if result.new_plays or result.updated_plays or result.beatmaps_updated:
                        append_log(
                            LOG_PATH,
                            f"Синхронизация: +{result.new_plays}, "
                            f"дополнено {result.updated_plays}, всего {result.total_plays}",
                        )
                    if last_error:
                        append_log(LOG_PATH, "Синхронизация восстановлена")
                        last_error = ""
                except Exception as exc:
                    message = str(exc)
                    now = time.time()
                    if message != last_error or now - last_error_at > 600:
                        append_log(LOG_PATH, f"Ошибка синхронизации: {message}")
                        last_error = message
                        last_error_at = now
                next_sync = time.time() + max(5, interval)
            time.sleep(1.0)
    except KeyboardInterrupt:
        pass
    finally:
        session_monitor.stop()
        if online_worker is not None:
            online_worker.stop_worker()
        if db is not None:
            db.close()
        append_log(LOG_PATH, "Фоновый трекер остановлен")
    return 0


def _init_console() -> None:
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
        sys.stderr.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass


def main(argv: Optional[List[str]] = None) -> int:
    _init_console()
    parser = argparse.ArgumentParser(
        description="Дневник сыгранных карт osu! (osu! stable)."
    )
    parser.add_argument("--osu-dir", help="папка osu! (где лежат scores.db и osu!.db)")
    parser.add_argument("--db", help="путь к базе программы")
    parser.add_argument("--interval", type=int, help="интервал опроса, секунд")
    parser.add_argument("--once", action="store_true", help="импортировать и выйти")
    parser.add_argument("--report", action="store_true", help="импортировать и напечатать отчёт")
    parser.add_argument("--sync", action="store_true", help="фоновый трекер без окна")
    parser.add_argument("--tray", action="store_true", help="запустить свёрнутым в трей")
    args = parser.parse_args(argv)

    _migrate_storage_dirs()
    install_exception_logging(LOG_PATH)

    config = load_config(CONFIG_PATH)
    db_path = Path(args.db).expanduser() if args.db else DB_PATH
    osu_dir = args.osu_dir or config.osu_dir or detect_osu_dir()
    interval = args.interval or config.interval

    if args.sync:
        if not osu_dir or not is_osu_dir(osu_dir):
            append_log(LOG_PATH, f"Фоновый трекер: папка osu! не найдена ({osu_dir})")
            return 1
        return run_headless(
            osu_dir, db_path, interval, config.target_od, config.player_filter,
            config.osu_user, config.osutrack_enabled,
            config.osu_client_id, config.osu_client_secret,
        )

    if args.once or args.report:
        if not osu_dir or not is_osu_dir(osu_dir):
            print("Папка osu! не найдена. Укажи её через --osu-dir.")
            return 1
        db = PlayDB(db_path)
        try:
            old_meta = db.get_meta("target_od", "")
            old_target = float(old_meta) if old_meta else 8.0
        except (TypeError, ValueError):
            old_target = 8.0
        db.set_meta("target_od", f"{config.target_od:g}")
        db.set_meta("local_player", db.most_common_player())
        db.set_player_filter(
            config.player_filter if "player_filter" in config.data
            else db.get_player_filter()
        )
        if abs(old_target - config.target_od) > 1e-9:
            db.reset_accuracy_od8()
        try:
            result = sync_once(db, osu_dir)
            if args.report:
                _print_report(db, str(osu_dir))
            else:
                print(
                    f"Добавлено {result.new_plays} записей, "
                    f"дополнено {result.updated_plays}, "
                    f"всего {result.total_plays}."
                )
        except (SyncError, ParseError) as exc:
            print(f"Ошибка: {exc}")
            return 1
        finally:
            db.close()
        return 0

    if not _acquire_gui_mutex():
        try:
            SHOW_REQUEST.write_text("1", encoding="utf-8")
        except OSError:
            pass
        _signal_existing_gui()
        _focus_existing_gui()
        return 0
    try:
        root = tk.Tk()

        def _tk_exception_handler(exc_type, exc_value, exc_tb) -> None:
            tb = "".join(
                traceback.format_exception(exc_type, exc_value, exc_tb)
            ).rstrip()
            append_log(LOG_PATH, f"CRASH (UI):\n{tb}")
            traceback.print_exception(exc_type, exc_value, exc_tb)

        root.report_callback_exception = _tk_exception_handler
        root.withdraw()
        append_log(
            LOG_PATH,
            f"GUI запущен (theme={config.theme}, lang={config.language}, "
            f"osu_dir={osu_dir or 'none'})",
        )
        app = App(root, CONFIG_PATH, db_path, osu_dir_override=args.osu_dir)
        if args.tray and app._hide_to_tray():
            pass
        else:
            root.deiconify()
            root.lift()
            root.focus_force()
            try:
                root.attributes("-topmost", True)
                root.after(
                    250, lambda: root.attributes("-topmost", False)
                )
            except tk.TclError:
                pass
        root.mainloop()
    finally:
        append_log(LOG_PATH, "GUI закрыт")
        _release_gui_mutex()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

