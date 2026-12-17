"""
Чтение памяти osu! stable (только чтение, без вмешательства в игру).

Использует нативную библиотеку на C (diary_core.dll) для быстрого
сканирования сигнатур, батч-чтения структур, инкрементального чтения
hit errors и расчёта UR/early/late без лишних аллокаций в Python.
При отсутствии DLL автоматически откатывается на встроенную Python-реализацию.

Работает как отдельный поток. Если фоновый трекер уже запущен,
второй экземпляр не стартует (именованный mutex).
"""

from __future__ import annotations

import ctypes
import os
import re
import struct
import sys
import threading
import time
import unicodedata
from ctypes import wintypes
from dataclasses import dataclass, field
from datetime import date, datetime, timedelta
from pathlib import Path
from typing import Callable, Dict, List, Optional, Tuple

from playlog_core import (
    LiveAttempt,
    PlayDB,
    accuracy_percent,
    effective_od,
    estimate_accuracy_od8,
    hit300_window,
    hit_rate_percent,
    unstable_rate,
)

try:
    from playlog_core import append_log
except ImportError:
    def append_log(path, message):
        pass


PROCESS_QUERY_INFORMATION = 0x0400
PROCESS_VM_READ = 0x0010
SYNCHRONIZE = 0x00100000
MEM_COMMIT = 0x1000
PAGE_GUARD = 0x100
PAGE_NOACCESS = 0x01
PAGE_EXECUTE = 0x10
PAGE_EXECUTE_READ = 0x20
PAGE_EXECUTE_READWRITE = 0x40
PAGE_EXECUTE_WRITECOPY = 0x80

STATUS_PLAY = 2
STATUS_RESULTS = 7

OSU_POLL_ONLY_PLAY = 1
OSU_POLL_WITH_TITLE = 2
OSU_MAX_ERRORS = 20000
OSU_MAX_PLAYER_CHARS = 104
OSU_MAX_TITLE_CHARS = 512

kernel32 = ctypes.windll.kernel32
psapi = ctypes.windll.psapi
user32 = ctypes.windll.user32

kernel32.OpenProcess.restype = wintypes.HANDLE
kernel32.OpenProcess.argtypes = [
    wintypes.DWORD, wintypes.BOOL, wintypes.DWORD,
]
kernel32.WaitForSingleObject.restype = wintypes.DWORD
kernel32.WaitForSingleObject.argtypes = [wintypes.HANDLE, wintypes.DWORD]
kernel32.CloseHandle.restype = wintypes.BOOL
kernel32.CloseHandle.argtypes = [wintypes.HANDLE]
kernel32.ReadProcessMemory.restype = wintypes.BOOL
kernel32.ReadProcessMemory.argtypes = [
    wintypes.HANDLE,
    ctypes.c_void_p,
    ctypes.c_void_p,
    ctypes.c_size_t,
    ctypes.POINTER(ctypes.c_size_t),
]
kernel32.QueryFullProcessImageNameW.restype = wintypes.BOOL
kernel32.QueryFullProcessImageNameW.argtypes = [
    wintypes.HANDLE,
    wintypes.DWORD,
    wintypes.LPWSTR,
    ctypes.POINTER(wintypes.DWORD),
]


class MEMORY_BASIC_INFORMATION(ctypes.Structure):
    _fields_ = [
        ("BaseAddress", ctypes.c_void_p),
        ("AllocationBase", ctypes.c_void_p),
        ("AllocationProtect", wintypes.DWORD),
        ("PartitionId", wintypes.WORD),
        ("RegionSize", ctypes.c_size_t),
        ("State", wintypes.DWORD),
        ("Protect", wintypes.DWORD),
        ("Type", wintypes.DWORD),
    ]


class _OsuPollResult(ctypes.Structure):
    _fields_ = [
        ("has_status", ctypes.c_int32),
        ("status", ctypes.c_int32),
        ("is_watching_replay", ctypes.c_int32),
        ("has_snapshot", ctypes.c_int32),
        ("mode", ctypes.c_int32),
        ("score", ctypes.c_int32),
        ("mods", ctypes.c_uint32),
        ("c300", ctypes.c_uint16),
        ("c100", ctypes.c_uint16),
        ("c50", ctypes.c_uint16),
        ("geki", ctypes.c_uint16),
        ("katu", ctypes.c_uint16),
        ("miss", ctypes.c_uint16),
        ("combo", ctypes.c_uint16),
        ("combo_max", ctypes.c_uint16),
        ("play_time_ms", ctypes.c_int32),
        ("errors_count", ctypes.c_int32),
        ("accuracy", ctypes.c_double),
        ("hp", ctypes.c_double),
        ("player_len", ctypes.c_int32),
        ("window_title_len", ctypes.c_int32),
        ("player", ctypes.c_wchar * OSU_MAX_PLAYER_CHARS),
        ("window_title", ctypes.c_wchar * OSU_MAX_TITLE_CHARS),
    ]


def _load_native_dll() -> Optional[ctypes.CDLL]:
    if os.name != "nt":
        return None
    candidates: List[Path] = []
    meipass = getattr(sys, "_MEIPASS", None)
    if meipass:
        candidates.append(Path(meipass) / "diary_core.dll")
    try:
        candidates.append(
            Path(sys.executable).resolve().parent / "diary_core.dll"
        )
    except OSError:
        pass
    try:
        candidates.append(
            Path(__file__).resolve().parent / "diary_core.dll"
        )
    except OSError:
        pass

    seen = set()
    for path in candidates:
        key = str(path).casefold()
        if key in seen or not path.is_file():
            continue
        seen.add(key)
        try:
            lib = ctypes.CDLL(str(path))
            lib.osu_find_pid.argtypes = []
            lib.osu_find_pid.restype = ctypes.c_uint32

            lib.osu_window_title.argtypes = [
                ctypes.c_uint32, ctypes.c_wchar_p, ctypes.c_int,
            ]
            lib.osu_window_title.restype = ctypes.c_int

            lib.osu_reader_create.argtypes = []
            lib.osu_reader_create.restype = ctypes.c_void_p

            lib.osu_reader_destroy.argtypes = [ctypes.c_void_p]
            lib.osu_reader_destroy.restype = None

            lib.osu_reader_close.argtypes = [ctypes.c_void_p]
            lib.osu_reader_close.restype = None

            lib.osu_reader_pid.argtypes = [ctypes.c_void_p]
            lib.osu_reader_pid.restype = ctypes.c_uint32

            lib.osu_reader_is_attached.argtypes = [ctypes.c_void_p]
            lib.osu_reader_is_attached.restype = ctypes.c_int

            lib.osu_reader_attach.argtypes = [ctypes.c_void_p]
            lib.osu_reader_attach.restype = ctypes.c_int

            lib.osu_reader_poll.argtypes = [
                ctypes.c_void_p,
                ctypes.POINTER(_OsuPollResult),
                ctypes.c_uint32,
            ]
            lib.osu_reader_poll.restype = ctypes.c_int

            lib.osu_reader_stash_errors.argtypes = [ctypes.c_void_p]
            lib.osu_reader_stash_errors.restype = None

            lib.osu_reader_clear_stashed_errors.argtypes = [ctypes.c_void_p]
            lib.osu_reader_clear_stashed_errors.restype = None

            lib.osu_reader_copy_errors.argtypes = [
                ctypes.c_void_p,
                ctypes.POINTER(ctypes.c_int32),
                ctypes.c_int,
            ]
            lib.osu_reader_copy_errors.restype = ctypes.c_int

            lib.osu_calc_error_stats.argtypes = [
                ctypes.POINTER(ctypes.c_int32),
                ctypes.c_int,
                ctypes.c_uint32,
                ctypes.c_double,
                ctypes.POINTER(ctypes.c_int),
                ctypes.POINTER(ctypes.c_double),
                ctypes.POINTER(ctypes.c_int),
                ctypes.POINTER(ctypes.c_int),
            ]
            lib.osu_calc_error_stats.restype = None

            lib.osu_reader_calc_stashed_stats.argtypes = [
                ctypes.c_void_p,
                ctypes.c_uint32,
                ctypes.c_double,
                ctypes.POINTER(ctypes.c_int),
                ctypes.POINTER(ctypes.c_double),
                ctypes.POINTER(ctypes.c_int),
                ctypes.POINTER(ctypes.c_int),
            ]
            lib.osu_reader_calc_stashed_stats.restype = None
            return lib
        except OSError:
            continue
    return None


_NATIVE = _load_native_dll()
NATIVE_BACKEND = _NATIVE is not None
_TITLE_TLS = threading.local()


def parse_pattern(text: str) -> Tuple[bytes, bytes]:
    parts = text.split()
    pattern = bytes(0 if part == "??" else int(part, 16) for part in parts)
    mask = bytes(0 if part == "??" else 0xFF for part in parts)
    return pattern, mask


PATTERNS = {
    "rulesetsAddr": parse_pattern("7D 15 A1 ?? ?? ?? ?? 85 C0"),
    "statusPtr": parse_pattern("48 83 F8 04 73 1E"),
    "playTimeAddr": parse_pattern("5E 5F 5D C3 A1 ?? ?? ?? ?? 89 ?? 04"),
    "canRunSlowlyAddr": parse_pattern("55 8B EC 80 3D ?? ?? ?? ?? 00 75 26 80 3D"),
}


def find_osu_pid() -> Optional[int]:
    if _NATIVE is not None:
        pid = int(_NATIVE.osu_find_pid())
        return pid if pid else None
    pids = (wintypes.DWORD * 4096)()
    needed = wintypes.DWORD()
    if not psapi.EnumProcesses(pids, ctypes.sizeof(pids), ctypes.byref(needed)):
        return None
    for index in range(needed.value // ctypes.sizeof(wintypes.DWORD)):
        pid = pids[index]
        if not pid:
            continue
        handle = kernel32.OpenProcess(
            PROCESS_QUERY_INFORMATION | PROCESS_VM_READ, False, pid
        )
        if not handle:
            continue
        buffer = ctypes.create_unicode_buffer(1024)
        size = wintypes.DWORD(1024)
        ok = kernel32.QueryFullProcessImageNameW(handle, 0, buffer, ctypes.byref(size))
        kernel32.CloseHandle(handle)
        if ok and buffer.value.lower().endswith("osu!.exe"):
            return int(pid)
    return None


def osu_window_title(pid: int) -> str:
    if not pid:
        return ""
    if _NATIVE is not None:
        buf = getattr(_TITLE_TLS, "buf", None)
        if buf is None:
            buf = ctypes.create_unicode_buffer(OSU_MAX_TITLE_CHARS)
            _TITLE_TLS.buf = buf
        length = int(_NATIVE.osu_window_title(int(pid), buf, OSU_MAX_TITLE_CHARS))
        return buf.value[:length] if length > 0 else ""

    titles: List[Tuple[int, str, str]] = []

    @ctypes.WINFUNCTYPE(wintypes.BOOL, wintypes.HWND, wintypes.LPARAM)
    def callback(hwnd, lparam):
        wpid = wintypes.DWORD()
        user32.GetWindowThreadProcessId(hwnd, ctypes.byref(wpid))
        if wpid.value != pid:
            return True
        length = user32.GetWindowTextLengthW(hwnd)
        if not length:
            return True
        buffer = ctypes.create_unicode_buffer(length + 1)
        user32.GetWindowTextW(hwnd, buffer, length + 1)
        title = buffer.value.strip()
        if not title.lower().startswith("osu!"):
            return True
        class_buffer = ctypes.create_unicode_buffer(256)
        user32.GetClassNameW(hwnd, class_buffer, 256)
        titles.append((int(hwnd), class_buffer.value, title))
        return True

    user32.EnumWindows(callback, 0)
    if not titles:
        return ""
    for _, class_name, title in titles:
        if class_name.startswith("WindowsForms10"):
            return title
    return titles[0][2]


_LEADING_DASH_RE = re.compile(r"^\s*-\s*")


def _normalize_title(text: str) -> str:
    text = unicodedata.normalize("NFKC", text or "")
    text = (
        text.replace("’", "'")
        .replace("`", "'")
        .replace("–", "-")
        .replace("—", "-")
        .casefold()
    )
    return " ".join(text.split())


_SKIN_CACHE: Dict[str, Tuple[int, str]] = {}


def read_current_skin(osu_dir: Optional[Path]) -> str:
    """Текущий скин из профильного osu!.*.cfg (с кэшем по mtime)."""
    if osu_dir is None:
        return ""
    try:
        candidates: List[Tuple[int, Path]] = []
        for entry in os.scandir(osu_dir):
            if not entry.is_file():
                continue
            low = entry.name.lower()
            if (
                low.startswith("osu!.")
                and low.endswith(".cfg")
                and low not in ("osu!.cfg", "osu!.user.cfg")
            ):
                try:
                    candidates.append((entry.stat().st_mtime_ns, Path(entry.path)))
                except OSError:
                    continue
        candidates.sort(key=lambda item: item[0], reverse=True)
        for mtime_ns, path in candidates:
            key = str(path).casefold()
            cached = _SKIN_CACHE.get(key)
            if cached is not None and cached[0] == mtime_ns:
                if cached[1]:
                    return cached[1]
                continue
            found_skin = ""
            try:
                with open(path, "r", encoding="utf-8-sig", errors="replace") as handle:
                    for line in handle:
                        if line.strip().lower().startswith("skin ="):
                            value = line.split("=", 1)[1].strip()
                            if value:
                                found_skin = value
                                break
            except OSError:
                continue
            _SKIN_CACHE[key] = (mtime_ns, found_skin)
            if found_skin:
                return found_skin
    except OSError:
        pass
    return ""


class TitleMatcher:
    """Сопоставляет 'Artist - Title [Diff]' из заголовка окна с md5 карты."""

    def __init__(self, db: PlayDB):
        self.db = db
        self._map: Dict[str, str] = {}
        self._by_short: Dict[str, List[str]] = {}
        self._loaded_at = 0.0
        self._db_stamp: Optional[Tuple[int, int, str]] = None
        self._last_query: str = ""
        self._last_result: Optional[str] = None

    def _current_stamp(self) -> Optional[Tuple[int, int, str]]:
        try:
            row = self.db.conn.execute(
                "SELECT COUNT(*), COALESCE(MAX(rowid), 0) FROM beatmaps"
            ).fetchone()
            osu_stamp = self.db.get_meta("osu_db_stamp", "")
            return (int(row[0] or 0), int(row[1] or 0), osu_stamp) if row else None
        except Exception:
            return None

    def refresh(self, force: bool = False, max_age: float = 30.0) -> None:
        now = time.time()
        if not force and now - self._loaded_at < max_age:
            return
        self._loaded_at = now
        stamp = self._current_stamp()
        if not force and stamp is not None and stamp == self._db_stamp and self._map:
            return
        mapping: Dict[str, str] = {}
        by_short: Dict[str, List[str]] = {}
        try:
            rows = self.db.conn.execute(
                "SELECT md5, artist, artist_u, title, title_u, diff FROM beatmaps"
            ).fetchall()
        except Exception:
            return
        norm = _normalize_title
        for row in rows:
            md5 = str(row["md5"])
            diff = row["diff"]
            a1, t1 = str(row["artist"]), str(row["title"])
            a2, t2 = str(row["artist_u"]), str(row["title_u"])
            variants = ((a1, t1),) if (a1 == a2 and t1 == t2) else ((a1, t1), (a2, t2))
            for artist, title in variants:
                if not artist and not title:
                    continue
                full = norm(f"{artist} - {title} [{diff}]")
                if full not in mapping:
                    mapping[full] = md5
                short = norm(f"{artist} - {title}")
                by_short.setdefault(short, []).append(md5)
        self._map = mapping
        self._by_short = by_short
        self._db_stamp = stamp
        self._last_query = ""
        self._last_result = None

    def match(self, window_title: str) -> Optional[str]:
        if not window_title:
            return None
        if window_title == self._last_query:
            return self._last_result
        text = window_title
        if text[:4].lower() == "osu!":
            text = text[4:]
        text = _LEADING_DASH_RE.sub("", text).strip()
        if not text:
            self._last_query = window_title
            self._last_result = None
            return None
        key = _normalize_title(text)
        md5 = self._map.get(key)
        if md5:
            self._last_query = window_title
            self._last_result = md5
            return md5
        candidates = self._by_short.get(key)
        result = candidates[0] if (candidates and len(set(candidates)) == 1) else None
        self._last_query = window_title
        self._last_result = result
        return result


@dataclass
class GameSnapshot:
    status: int
    mode: int
    score: int
    mods: int
    c300: int
    c100: int
    c50: int
    geki: int
    katu: int
    miss: int
    combo: int
    combo_max: int
    accuracy: float
    hp: float
    errors: List[int] = field(default_factory=list)
    play_time_ms: int = 0
    player: str = ""
    errors_count: int = 0

    def __post_init__(self) -> None:
        if self.errors and self.errors_count == 0:
            self.errors_count = len(self.errors)

    @property
    def total_hits(self) -> int:
        return self.c300 + self.c100 + self.c50 + self.geki + self.katu


class StateBridge:
    """Читает память osu! stable. Использует C-библиотеку diary_core.dll."""

    def __init__(self):
        self._native_ptr = _NATIVE.osu_reader_create() if _NATIVE is not None else None
        self._poll_res = _OsuPollResult() if self._native_ptr else None
        self._err_copy_buf = None
        self.pid: Optional[int] = None
        self.handle = None
        self.patterns: Dict[str, int] = {}
        self._scan_lock = threading.Lock()

    def __del__(self) -> None:
        ptr = getattr(self, "_native_ptr", None)
        if ptr and _NATIVE is not None:
            try:
                _NATIVE.osu_reader_destroy(ptr)
            except Exception:
                pass
            self._native_ptr = None

    @property
    def is_attached(self) -> bool:
        if self._native_ptr and _NATIVE is not None:
            return bool(_NATIVE.osu_reader_is_attached(self._native_ptr))
        return bool(self.handle and self.pid and self.patterns)

    def close(self) -> None:
        if self._native_ptr and _NATIVE is not None:
            _NATIVE.osu_reader_close(self._native_ptr)
        if self.handle:
            kernel32.CloseHandle(self.handle)
        self.handle = None
        self.pid = None
        self.patterns = {}

    def attach(self) -> bool:
        if self._native_ptr and _NATIVE is not None:
            ok = bool(_NATIVE.osu_reader_attach(self._native_ptr))
            if ok:
                pid = int(_NATIVE.osu_reader_pid(self._native_ptr))
                self.pid = pid if pid else None
                self.handle = self._native_ptr
                return True
            self.pid = None
            self.handle = None
            return False

        if self.handle and self.pid:
            wait_result = int(kernel32.WaitForSingleObject(self.handle, 0))
            if wait_result != 0x00000102:
                self.close()
                return False
            if not self.patterns:
                self.close()
            else:
                return True
        pid = find_osu_pid()
        if not pid:
            return False
        handle = kernel32.OpenProcess(
            PROCESS_QUERY_INFORMATION | PROCESS_VM_READ | SYNCHRONIZE,
            False,
            pid,
        )
        if not handle:
            return False
        self.pid = pid
        self.handle = handle
        self.patterns = {}
        if not self._resolve_patterns():
            self.close()
            return False
        return True

    def poll(
        self,
        only_play: bool = True,
        with_title: bool = True,
        copy_errors: bool = False,
    ) -> Tuple[Optional[int], bool, str, Optional[GameSnapshot]]:
        """Один нативный вызов: (status, is_replay, window_title, snapshot)."""
        if self._native_ptr and _NATIVE is not None and self._poll_res is not None:
            flags = 0
            if only_play:
                flags |= OSU_POLL_ONLY_PLAY
            if with_title:
                flags |= OSU_POLL_WITH_TITLE
            res = self._poll_res
            ok = _NATIVE.osu_reader_poll(self._native_ptr, ctypes.byref(res), flags)
            if not ok:
                return None, False, "", None
            status = int(res.status) if res.has_status else None
            is_replay = bool(res.is_watching_replay)
            title = res.window_title[:res.window_title_len] if res.window_title_len > 0 else ""
            if not res.has_snapshot:
                return status, is_replay, title, None
            errors: List[int] = []
            err_count = int(res.errors_count)
            if copy_errors and err_count > 0:
                if self._err_copy_buf is None:
                    self._err_copy_buf = (ctypes.c_int32 * OSU_MAX_ERRORS)()
                got = int(
                    _NATIVE.osu_reader_copy_errors(
                        self._native_ptr, self._err_copy_buf, OSU_MAX_ERRORS
                    )
                )
                errors = list(self._err_copy_buf[:got])
            player = res.player[:res.player_len] if res.player_len > 0 else ""
            snap = GameSnapshot(
                status=int(res.status),
                mode=int(res.mode),
                score=int(res.score),
                mods=int(res.mods),
                c300=int(res.c300),
                c100=int(res.c100),
                c50=int(res.c50),
                geki=int(res.geki),
                katu=int(res.katu),
                miss=int(res.miss),
                combo=int(res.combo),
                combo_max=int(res.combo_max),
                accuracy=float(res.accuracy),
                hp=float(res.hp),
                errors=errors,
                play_time_ms=int(res.play_time_ms),
                player=player,
                errors_count=err_count,
            )
            return status, is_replay, title, snap

        status = self.status()
        is_replay = self.is_watching_replay() if status == STATUS_PLAY else False
        title = osu_window_title(self.pid or 0) if with_title else ""
        if only_play and (status != STATUS_PLAY or is_replay):
            return status, is_replay, title, None
        snap = self.snapshot()
        return status, is_replay, title, snap

    def stash_errors(self) -> None:
        if self._native_ptr and _NATIVE is not None:
            _NATIVE.osu_reader_stash_errors(self._native_ptr)

    def clear_stashed_errors(self) -> None:
        if self._native_ptr and _NATIVE is not None:
            _NATIVE.osu_reader_clear_stashed_errors(self._native_ptr)

    def calc_stashed_stats(
        self, mods: int, window_ms: float
    ) -> Optional[Tuple[Optional[float], int, int]]:
        if not (self._native_ptr and _NATIVE is not None):
            return None
        has_ur = ctypes.c_int(0)
        out_ur = ctypes.c_double(0.0)
        out_early = ctypes.c_int(0)
        out_late = ctypes.c_int(0)
        _NATIVE.osu_reader_calc_stashed_stats(
            self._native_ptr,
            int(mods) & 0xFFFFFFFF,
            float(window_ms),
            ctypes.byref(has_ur),
            ctypes.byref(out_ur),
            ctypes.byref(out_early),
            ctypes.byref(out_late),
        )
        ur_val = float(out_ur.value) if has_ur.value else None
        return ur_val, int(out_early.value), int(out_late.value)


    def read(self, address: int, size: int) -> bytes:
        if not self.handle or self._native_ptr:
            raise OSError("direct Python read not used in native mode")
        buffer = ctypes.create_string_buffer(size)
        read = ctypes.c_size_t(0)
        ok = kernel32.ReadProcessMemory(
            self.handle, ctypes.c_void_p(address), buffer, size, ctypes.byref(read)
        )
        if not ok or read.value != size:
            raise OSError(
                f"ReadProcessMemory 0x{address:X} size {size} failed"
            )
        return buffer.raw

    def u8(self, address: int) -> int:
        return self.read(address, 1)[0]

    def u16(self, address: int) -> int:
        return struct.unpack("<H", self.read(address, 2))[0]

    def u32(self, address: int) -> int:
        return struct.unpack("<I", self.read(address, 4))[0]

    def i32(self, address: int) -> int:
        return struct.unpack("<i", self.read(address, 4))[0]

    def f64(self, address: int) -> float:
        return struct.unpack("<d", self.read(address, 8))[0]

    def sharp_string(self, address: int) -> str:
        """Имя игрока в памяти stable: длина на +4, UTF-16 с +8."""
        if not address:
            return ""
        try:
            length = self.u32(address + 4)
            if not (0 < length < 100):
                return ""
            raw = self.read(address + 8, length * 2)
            return raw.decode("utf-16-le", "replace")
        except (OSError, struct.error):
            return ""

    def _exec_regions(self) -> List[Tuple[int, int]]:
        result: List[Tuple[int, int]] = []
        address = 0
        mbi = MEMORY_BASIC_INFORMATION()
        while address < 0x80000000:
            size = kernel32.VirtualQueryEx(
                self.handle,
                ctypes.c_void_p(address),
                ctypes.byref(mbi),
                ctypes.sizeof(mbi),
            )
            if not size:
                break
            base = int(mbi.BaseAddress or 0)
            region_size = int(mbi.RegionSize or 0)
            if region_size <= 0:
                break
            if (
                mbi.State == MEM_COMMIT
                and (mbi.Protect & (
                    PAGE_EXECUTE | PAGE_EXECUTE_READ |
                    PAGE_EXECUTE_READWRITE | PAGE_EXECUTE_WRITECOPY
                ))
                and not (mbi.Protect & (PAGE_GUARD | PAGE_NOACCESS))
            ):
                result.append((base, region_size))
            address = base + region_size
        return result

    def _resolve_patterns(self) -> bool:
        with self._scan_lock:
            regions = self._exec_regions()
            if not regions:
                return False
            compiled = {}
            for name, (pattern, mask) in PATTERNS.items():
                best_start, best_len = 0, 0
                cur_start, cur_len = 0, 0
                for index, byte_mask in enumerate(mask):
                    if byte_mask:
                        if cur_len == 0:
                            cur_start = index
                        cur_len += 1
                        if cur_len > best_len:
                            best_len = cur_len
                            best_start = cur_start
                    else:
                        cur_len = 0
                needle = pattern[best_start:best_start + best_len]
                compiled[name] = (pattern, mask, needle, best_start)

            found: Dict[str, int] = {}
            chunk = 1024 * 1024
            for base, region_size in regions:
                pos = 0
                while pos < region_size:
                    size = min(chunk, region_size - pos)
                    try:
                        data = self.read(base + pos, size)
                    except OSError:
                        pos += size
                        continue
                    for name, (pattern, mask, needle, needle_off) in compiled.items():
                        if name in found:
                            continue
                        search_from = 0
                        while True:
                            hit = data.find(needle, search_from)
                            if hit < 0:
                                break
                            at = hit - needle_off
                            if at >= 0 and at + len(pattern) <= len(data):
                                if all(
                                    not mask[index]
                                    or data[at + index] == pattern[index]
                                    for index in range(len(mask))
                                ):
                                    found[name] = base + pos + at
                                    break
                            search_from = hit + 1
                    pos += size
                if len(found) == len(compiled):
                    break
            self.patterns = found
            return {"rulesetsAddr", "statusPtr", "playTimeAddr"}.issubset(found)

    def status(self) -> Optional[int]:
        if self._native_ptr and _NATIVE is not None:
            st, _, _, _ = self.poll(only_play=True, with_title=False)
            return st
        try:
            pointer = self.u32(self.patterns["statusPtr"] - 4)
            if not 0x10000 <= pointer < 0x80000000:
                return None
            value = self.u32(pointer)
            if 0 <= value <= 100:
                return value
        except (OSError, KeyError, struct.error):
            pass
        return None

    def play_time_ms(self) -> int:
        if self._native_ptr and _NATIVE is not None:
            _, _, _, snap = self.poll(only_play=False, with_title=False)
            return snap.play_time_ms if snap is not None else 0
        try:
            return int(self.i32(self.u32(self.patterns["playTimeAddr"] + 0x5)))
        except (OSError, KeyError, struct.error):
            return 0

    def is_watching_replay(self) -> bool:
        if self._native_ptr and _NATIVE is not None:
            _, rep, _, _ = self.poll(only_play=True, with_title=False)
            return rep
        try:
            return bool(self.u8(self.u32(self.patterns["canRunSlowlyAddr"] + 0x46)))
        except (OSError, KeyError, struct.error):
            return False

    def ruleset_address(self) -> Optional[int]:
        try:
            return self.u32(self.u32(self.patterns["rulesetsAddr"] - 0xB) + 0x4)
        except (OSError, KeyError, struct.error):
            return None

    def snapshot(self) -> Optional[GameSnapshot]:
        """Читает текущую игровую сессию. None, если osu! не в игре."""
        if self._native_ptr and _NATIVE is not None:
            _, _, _, snap = self.poll(
                only_play=False, with_title=False, copy_errors=True
            )
            return snap
        try:
            status = self.status()
            if status is None:
                return None
            ruleset = self.ruleset_address()
            if not ruleset:
                return None
            gameplay = self.u32(ruleset + 0x64)
            if not gameplay:
                return None
            score_base = self.u32(gameplay + 0x38)
            if not score_base:
                return None
            hp_base = self.u32(gameplay + 0x40)
            acc_base = self.u32(gameplay + 0x48)

            hp = self.f64(hp_base + 0x1C) if hp_base else 1.0
            accuracy = self.f64(acc_base + 0xC) if acc_base else 0.0
            mode = self.i32(score_base + 0x64)
            c300 = self.u16(score_base + 0x8A)
            c100 = self.u16(score_base + 0x88)
            c50 = self.u16(score_base + 0x8C)
            geki = self.u16(score_base + 0x8E)
            katu = self.u16(score_base + 0x90)
            miss = self.u16(score_base + 0x92)
            combo_current = self.u16(score_base + 0x94)
            combo_max = self.u16(score_base + 0x68)
            score = 0
            try:
                score_processor = self.i32(score_base + 0x54)
                score = (
                    self.i32(ruleset + 0xF8)
                    if score_processor
                    else self.i32(score_base + 0x78)
                )
            except (OSError, struct.error):
                score = 0
            mods = 0
            try:
                mods_ptr = self.u32(score_base + 0x1C)
                if mods_ptr:
                    mods = self.i32(mods_ptr + 0xC) ^ self.i32(mods_ptr + 0x8)
                    mods &= 0xFFFFFFFF
            except (OSError, struct.error):
                mods = 0

            errors = self._read_errors(score_base)
            player = ""
            try:
                player = self.sharp_string(self.u32(score_base + 0x28))
            except (OSError, struct.error):
                player = ""
            return GameSnapshot(
                status=status,
                mode=mode,
                score=score,
                mods=mods,
                c300=c300,
                c100=c100,
                c50=c50,
                geki=geki,
                katu=katu,
                miss=miss,
                combo=combo_current,
                combo_max=combo_max,
                accuracy=accuracy,
                hp=hp,
                errors=errors,
                play_time_ms=self.play_time_ms(),
                player=player,
                errors_count=len(errors),
            )
        except (OSError, KeyError, struct.error):
            return None

    def _read_errors(self, score_base: int) -> List[int]:
        try:
            base = self.u32(score_base + 0x38)
            if not base:
                return []
            items = self.u32(base + 0x4)
            size = self.u32(base + 0xC)
            if not items or size <= 0 or size > OSU_MAX_ERRORS:
                return []
            raw = self.read(items + 0x8, size * 4)
            values = list(struct.unpack(f"<{size}i", raw))
            return [v for v in values if -10_000 <= v <= 10_000]
        except (OSError, struct.error):
            return []


@dataclass
class ActiveAttempt:
    md5: str
    title: str
    started: datetime
    last_snapshot: GameSnapshot
    prev_combo: int
    prev_miss: int
    skin: str = ""
    slider_breaks: int = 0
    stashed_errors_count: int = 0


class SessionMonitor:
    def __init__(
        self,
        db_path: Path,
        osu_dir: Optional[Path] = None,
        on_event: Optional[Callable[[Dict[str, object]], None]] = None,
        log_path: Optional[Path] = None,
        logger: Optional[Callable[[str], None]] = None,
    ):
        self.db_path = Path(db_path)
        self.osu_dir = Path(osu_dir) if osu_dir else None
        self.on_event = on_event
        self.log_path = log_path
        self.logger = logger or (lambda message: None)
        self.memory = StateBridge()
        self.db: Optional[PlayDB] = None
        self.matcher: Optional[TitleMatcher] = None
        self.stop_event = threading.Event()
        self.thread: Optional[threading.Thread] = None
        self.mutex = None
        self.current: Optional[ActiveAttempt] = None
        self._last_title = ""
        self._last_unmatched = ""
        self._last_tick_log = 0.0
        self._next_attach = 0.0
        self._session_id: Optional[int] = None
        self._session_pid: Optional[int] = None
        self._session_day = ""
        self._session_last_touch = 0.0


    def start(self, log_failure: bool = True) -> bool:
        if self.thread and self.thread.is_alive():
            return True
        if not self._acquire_mutex():
            if log_failure:
                self._log("Live: трекер уже запущен другим процессом")
            return False
        self.thread = threading.Thread(
            target=self._run, name="osu-playlog-live", daemon=True
        )
        self.thread.start()
        return True

    def is_alive(self) -> bool:
        return bool(self.thread and self.thread.is_alive())

    def stop(self) -> None:
        self.stop_event.set()
        if self.thread:
            self.thread.join(timeout=2.0)
        self.memory.close()
        if self.mutex and os.name == "nt":
            try:
                kernel32.CloseHandle(self.mutex)
            except Exception:
                pass
            self.mutex = None

    def _acquire_mutex(self) -> bool:
        if os.name != "nt":
            return True
        handle = kernel32.CreateMutexW(None, False, "Local\\OsuPlayLogLive")
        if not handle:
            return True
        if kernel32.GetLastError() == 183:
            kernel32.CloseHandle(handle)
            return False
        self.mutex = handle
        return True

    def _log(self, message: str) -> None:
        self.logger(message)
        if self.log_path:
            append_log(self.log_path, message)


    @staticmethod
    def _lower_thread_priority() -> None:
        if os.name != "nt":
            return
        try:
            kernel32.SetThreadPriority(kernel32.GetCurrentThread(), -1)
        except Exception:
            pass

    def _run(self) -> None:
        self._lower_thread_priority()
        self._log(
            "Live: бэкенд "
            + ("C (diary_core.dll)" if NATIVE_BACKEND else "Python fallback")
        )
        try:
            self.db = PlayDB(self.db_path)
            self.matcher = TitleMatcher(self.db)
            self.matcher.refresh(force=True)
            if find_osu_pid() is None:
                self.db.close_stale_sessions()
            while not self.stop_event.is_set():
                try:
                    self._tick()
                except Exception as exc:
                    now = time.time()
                    if now - self._last_tick_log > 30:
                        self._log(f"Live: ошибка: {exc}")
                        self._last_tick_log = now
                    self.memory.close()
                delay = 0.25 if self.memory.is_attached else 1.5
                self.stop_event.wait(delay)
        except Exception as exc:
            self._log(f"Live: не удалось запустить: {exc}")
        finally:
            self._finish_current(completed=False, reason="tracker_stop")
            if self.db is not None:
                self.db.close()

    def _start_session(self, pid: int, started_at: str = "") -> None:
        if self.db is None:
            return
        now = started_at or datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        player = self.db.get_meta("local_player", "") or self.db.most_common_player()
        try:
            self._session_id = self.db.start_session(now, player, osu_pid=pid)
            self._session_pid = int(pid or 0)
            self._session_day = now[:10]
            self._session_last_touch = time.time()
            self._log("Live: сессия osu! открыта")
        except Exception as exc:
            self._log(f"Live: не удалось записать сессию: {exc}")
            self._session_id = None
            self._session_day = ""

    def _resume_session(self, pid: int) -> bool:
        if self.db is None:
            return False
        try:
            session = self.db.latest_open_session()
            if not session:
                return False
            session_id = int(session.get("id") or 0)
            session_pid = int(session.get("osu_pid") or 0)
            last_seen = str(session.get("last_seen") or "")
            legacy = session_pid <= 0 and self._recent_session(last_seen)
            if session_pid != pid and not legacy:
                return False
            now = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
            self.db.resume_session(session_id, pid, now)
            self.db.close_stale_sessions(keep_id=session_id)
            self._session_id = session_id
            self._session_pid = int(pid or 0)
            self._session_day = str(
                session.get("day") or session.get("started_at") or ""
            )[:10]
            self._session_last_touch = time.time()
            self._log("Live: сессия osu! продолжена")
            return True
        except Exception as exc:
            self._log(f"Live: не удалось продолжить сессию: {exc}")
            return False

    @staticmethod
    def _recent_session(stamp: str, limit_seconds: float = 900.0) -> bool:
        """Старые сессии без pid продолжаем, только если они свежие."""
        try:
            seen = datetime.strptime(stamp, "%Y-%m-%d %H:%M:%S")
        except (TypeError, ValueError):
            return False
        return (datetime.now() - seen).total_seconds() <= limit_seconds

    def _touch_session(self) -> None:
        if self.db is None or self._session_id is None:
            return
        now = time.time()
        if now - self._session_last_touch < 30:
            return
        self._session_last_touch = now
        try:
            self.db.touch_session(
                self._session_id,
                datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
            )
        except Exception:
            pass

    def _end_session(self) -> None:
        if self.db is not None and self._session_id is not None:
            try:
                self.db.end_session(
                    self._session_id,
                    datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
                )
                self.db.split_sessions_by_day()
                self._log("Live: сессия завершена")
            except Exception:
                pass
        self._session_id = None
        self._session_pid = None
        self._session_day = ""

    def _roll_session_day(self, pid: int) -> None:
        """Делит сессию на границе календарного дня."""
        if self.db is None or self._session_id is None:
            return
        today = date.today().isoformat()
        if self._session_day == today:
            return
        old_day = self._session_day or today
        boundary = f"{old_day} 23:59:59"
        try:
            self.db.end_session(self._session_id, boundary)
        except Exception as exc:
            self._log(f"Live: не удалось разделить сессию: {exc}")
            return
        self._log("Live: сессия разделена на новый день")
        self._session_id = None
        self._session_pid = None
        self._session_day = ""
        self._start_session(pid, started_at=f"{today} 00:00:00")

    def _tick(self) -> None:
        if not self.memory.is_attached:
            now = time.time()
            if now < self._next_attach:
                return
            self._next_attach = now + 1.5
        if not self.memory.attach():
            if self.current is not None:
                self._finish_current(completed=False, reason="osu_exit")
            self._end_session()
            return

        pid = int(self.memory.pid or 0)
        if self._session_id is None:
            if not self._resume_session(pid):
                if self.db is not None:
                    self.db.close_stale_sessions()
                self._start_session(pid)
        elif self._session_pid != pid:
            self._end_session()
            self._start_session(pid)
        else:
            self._touch_session()
        self._roll_session_day(pid)

        if self.matcher is not None:
            self.matcher.refresh()

        status, is_replay, title, snapshot = self.memory.poll(
            only_play=True, with_title=True, copy_errors=False
        )

        if title and title != self._last_title:
            self._last_title = title

        if status == STATUS_PLAY:
            if is_replay:
                if self.current is not None:
                    self._finish_current(
                        completed=False, reason="replay", is_replay=True
                    )
                return
            if snapshot is not None:
                md5 = self.matcher.match(title) if self.matcher else None
                if not md5:
                    if title and title != self._last_unmatched:
                        self._last_unmatched = title
                    return
                self._update_attempt(md5, title, snapshot)
                return

        if status == STATUS_RESULTS and self.current is not None:
            completed = 1 if self.current.last_snapshot.hp > 0 else 0
            self._finish_current(
                completed=bool(completed), reason="results", is_replay=is_replay
            )
            return

        if self.current is not None:
            self._finish_current(
                completed=False, reason="left_play", is_replay=is_replay
            )


    def _update_attempt(self, md5: str, title: str, snapshot: GameSnapshot) -> None:
        now = datetime.now()
        if self.current is None or self.current.md5 != md5:
            if self.current is not None:
                self._finish_current(completed=False, reason="map_changed")
            play_seconds = max(0.0, min(snapshot.play_time_ms / 1000.0, 3600.0))
            started = now - timedelta(seconds=play_seconds)
            self.memory.stash_errors()
            self.current = ActiveAttempt(
                md5=md5,
                title=title,
                started=started,
                last_snapshot=snapshot,
                prev_combo=snapshot.combo,
                prev_miss=snapshot.miss,
                skin=read_current_skin(self.osu_dir),
                stashed_errors_count=snapshot.errors_count,
            )
            return

        if snapshot.total_hits + 2 < self.current.last_snapshot.total_hits or (
            snapshot.errors_count + 2 < self.current.last_snapshot.errors_count
            and snapshot.total_hits <= 2
        ):
            self._finish_current(completed=False, reason="retry")
            play_seconds = max(0.0, min(snapshot.play_time_ms / 1000.0, 3600.0))
            self.memory.stash_errors()
            self.current = ActiveAttempt(
                md5=md5,
                title=title,
                started=now - timedelta(seconds=play_seconds),
                last_snapshot=snapshot,
                prev_combo=snapshot.combo,
                prev_miss=snapshot.miss,
                skin=read_current_skin(self.osu_dir),
                stashed_errors_count=snapshot.errors_count,
            )
            return

        if (
            snapshot.combo < self.current.prev_combo
            and snapshot.miss == self.current.prev_miss
            and self.current.prev_combo >= 10
        ):
            self.current.slider_breaks += 1

        if snapshot.errors_count != self.current.stashed_errors_count:
            self.memory.stash_errors()
            self.current.stashed_errors_count = snapshot.errors_count

        self.current.last_snapshot = snapshot
        self.current.prev_combo = snapshot.combo
        self.current.prev_miss = snapshot.miss

    def _finish_current(
        self,
        completed: bool,
        reason: str,
        is_replay: Optional[bool] = None,
    ) -> None:
        attempt = self.current
        self.current = None
        if attempt is None:
            return
        if reason == "tracker_stop":
            self.memory.clear_stashed_errors()
            return
        if self.db is None:
            self.memory.clear_stashed_errors()
            return

        if is_replay is None:
            try:
                is_replay = self.memory.is_watching_replay()
            except Exception:
                is_replay = False
        if is_replay:
            self.memory.clear_stashed_errors()
            return

        snapshot = attempt.last_snapshot
        actual_end = datetime.now()
        if completed:
            end_reason = "completed"
        elif snapshot.hp <= 0:
            end_reason = "fail"
        else:
            end_reason = "exit"

        accuracy = accuracy_percent(
            snapshot.mode, snapshot.c300, snapshot.c100, snapshot.c50,
            snapshot.geki, snapshot.katu, snapshot.miss, snapshot.mods,
        )
        hit_rate = hit_rate_percent(
            snapshot.mode, snapshot.c300, snapshot.c100, snapshot.c50,
            snapshot.geki, snapshot.katu, snapshot.miss,
        )

        od = 5.0
        try:
            row = self.db.conn.execute(
                "SELECT od FROM beatmaps WHERE md5=?", (attempt.md5,)
            ).fetchone()
            if row and row["od"] is not None:
                od = float(row["od"])
        except Exception:
            pass

        window = hit300_window(effective_od(od, snapshot.mods))
        native_stats = self.memory.calc_stashed_stats(snapshot.mods, window)
        self.memory.clear_stashed_errors()
        if native_stats is not None:
            ur, early, late = native_stats
        else:
            ur = unstable_rate(snapshot.errors, snapshot.mods)
            early = sum(1 for value in snapshot.errors if value < -window)
            late = sum(1 for value in snapshot.errors if value > window)

        try:
            target_od = float(self.db.get_meta("target_od", "8") or 8)
        except (TypeError, ValueError):
            target_od = 8.0
        accuracy_od8 = estimate_accuracy_od8(
            effective_od(od, snapshot.mods), accuracy, snapshot.mode, target_od
        )

        start_ticks = int(
            (attempt.started - datetime(1, 1, 1)).total_seconds() * 10_000_000
        )

        record = LiveAttempt(
            md5=attempt.md5,
            ticks=start_ticks,
            played_at=actual_end.strftime("%Y-%m-%d %H:%M:%S"),
            day=actual_end.strftime("%Y-%m-%d"),
            score=snapshot.score,
            mods=snapshot.mods,
            mode=snapshot.mode,
            c300=snapshot.c300,
            c100=snapshot.c100,
            c50=snapshot.c50,
            geki=snapshot.geki,
            katu=snapshot.katu,
            miss=snapshot.miss,
            combo=snapshot.combo_max,
            player=(
                snapshot.player
                or self.db.get_meta("local_player", "")
                or self.db.most_common_player()
            ),
            accuracy=accuracy,
            hit_rate=hit_rate,
            ur=ur,
            completed=1 if completed else 0,
            slider_breaks=attempt.slider_breaks,
            early_hits=early,
            late_hits=late,
            accuracy_od8=accuracy_od8,
            skin=attempt.skin,
            duration_ms=max(0, int(snapshot.play_time_ms)),
            end_reason=end_reason,
        )
        inserted, updated = self.db.insert_live_attempt(record)
        if inserted or updated:
            if self.on_event:
                self.on_event({
                    "type": "attempt",
                    "md5": attempt.md5,
                    "title": attempt.title,
                    "completed": completed,
                    "ur": ur,
                    "inserted": inserted,
                    "updated": updated,
                })


def probe(db_path: Path, seconds: float = 2.0) -> int:
    """Отладочный вывод: статус, карта, hit errors и UR без записи в базу."""
    db = PlayDB(db_path)
    matcher = TitleMatcher(db)
    matcher.refresh(force=True)
    memory = StateBridge()
    try:
        print(f"Backend: {'native C (diary_core.dll)' if NATIVE_BACKEND else 'Python fallback'}")
        if not memory.attach():
            print("osu! не запущен или сигнатуры не найдены")
            return 1
        deadline = time.time() + seconds
        last = None
        while time.time() < deadline:
            status, _rep, title, snapshot = memory.poll(
                only_play=False, with_title=True, copy_errors=True
            )
            md5 = matcher.match(title)
            if snapshot is not None:
                ur = unstable_rate(snapshot.errors, snapshot.mods)
                info = (
                    f"status={status} title={title!r} md5={md5} "
                    f"hits={snapshot.c300, snapshot.c100, snapshot.c50, snapshot.miss} "
                    f"combo={snapshot.combo}/{snapshot.combo_max} "
                    f"acc={snapshot.accuracy:.2f} hp={snapshot.hp:.1f} "
                    f"errors={snapshot.errors_count} UR={ur}"
                )
                if info != last:
                    print(info, flush=True)
                    last = info
            time.sleep(0.25)
        return 0
    finally:
        memory.close()
        db.close()


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description="osu! live memory probe")
    parser.add_argument("--db", default=str(Path(__file__).resolve().parent / "play_log.db"))
    parser.add_argument("--probe", action="store_true")
    parser.add_argument("--seconds", type=float, default=2.0)
    args = parser.parse_args()
    if args.probe:
        raise SystemExit(probe(Path(args.db), args.seconds))
    print(
        f"Backend: {'native C (diary_core.dll)' if NATIVE_BACKEND else 'Python fallback'}. "
        "Используй --probe или импортируй SessionMonitor."
    )
