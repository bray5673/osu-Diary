"""
osu!Diary — ядро.

Читает локальные данные osu! stable:
  * scores.db  — все сохранённые результаты (одна запись = одна сыгранная карта);
  * osu!.db    — названия карт (исполнитель, трек, сложность).

Складывает историю в собственную SQLite-базу, поэтому записи сохраняются,
даже если osu! потом удалит локальные результаты.
"""

from __future__ import annotations

import functools
import json
import math
import os
import sqlite3
import struct
import sys
import threading
import traceback
from dataclasses import dataclass, field
from datetime import date, datetime, timedelta
from pathlib import Path
from typing import Callable, Dict, Iterable, List, Optional, Sequence, Tuple


APP_NAME = "osu!Diary"
APP_VERSION = "1.4.0"


class ParseError(Exception):
    pass


class SyncError(Exception):
    pass


WEEKDAYS_SHORT = ("пн", "вт", "ср", "чт", "пт", "сб", "вс")
MONTHS_GENITIVE = (
    "января", "февраля", "марта", "апреля", "мая", "июня",
    "июля", "августа", "сентября", "октября", "ноября", "декабря",
)
MONTHS_SHORT = (
    "янв", "фев", "мар", "апр", "май", "июн",
    "июл", "авг", "сен", "окт", "ноя", "дек",
)
MODE_NAMES = {0: "osu!", 1: "taiko", 2: "catch", 3: "mania"}

MOD_BITS: Tuple[Tuple[int, str], ...] = (
    (1 << 0, "NF"), (1 << 1, "EZ"), (1 << 2, "TD"), (1 << 3, "HD"),
    (1 << 4, "HR"), (1 << 5, "SD"), (1 << 6, "DT"), (1 << 7, "RX"),
    (1 << 8, "HT"), (1 << 9, "NC"), (1 << 10, "FL"), (1 << 11, "AT"),
    (1 << 12, "SO"), (1 << 13, "AP"), (1 << 14, "PF"), (1 << 15, "4K"),
    (1 << 16, "5K"), (1 << 17, "6K"), (1 << 18, "7K"), (1 << 19, "8K"),
    (1 << 20, "FI"), (1 << 21, "RN"), (1 << 22, "CN"), (1 << 23, "TG"),
    (1 << 24, "9K"), (1 << 25, "KC"), (1 << 26, "1K"), (1 << 27, "3K"),
    (1 << 28, "2K"), (1 << 29, "V2"), (1 << 30, "MR"),
)


def plural(n: int, one: str, few: str, many: str) -> str:
    n = abs(int(n)) % 100
    if 11 <= n <= 14:
        return many
    n %= 10
    if n == 1:
        return one
    if 2 <= n <= 4:
        return few
    return many


def fmt_int(n: int) -> str:
    return f"{int(n):,}".replace(",", " ")


MOD_LONG_NAMES = {
    "NF": "No Fail", "EZ": "Easy", "TD": "Touch Device", "HD": "Hidden",
    "HR": "Hard Rock", "SD": "Sudden Death", "DT": "Double Time",
    "RX": "Relax", "HT": "Half Time", "NC": "Nightcore", "FL": "Flashlight",
    "AT": "Auto", "SO": "Spun Out", "AP": "Autopilot", "PF": "Perfect",
    "4K": "4 keys", "5K": "5 keys", "6K": "6 keys", "7K": "7 keys",
    "8K": "8 keys", "9K": "9 keys", "1K": "1 key", "2K": "2 keys",
    "3K": "3 keys", "FI": "Fade In", "RN": "Random", "CN": "Cinema",
    "TG": "Target Practice", "KC": "Key Coop", "V2": "ScoreV2",
    "MR": "Mirror",
}


def _mod_names(mods: Optional[int]) -> List[str]:
    if not mods:
        return []
    names = []
    value = int(mods)
    for bit, name in MOD_BITS:
        if value & bit:
            names.append(name)
    if "NC" in names and "DT" in names:
        names.remove("DT")
    if "PF" in names and "SD" in names:
        names.remove("SD")
    return names


def mods_to_str(mods: Optional[int]) -> str:
    """Битовая маска модов stable -> 'HDDT' и т.п."""
    return "".join(_mod_names(mods))


def mods_to_pretty(mods: Optional[int]) -> str:
    names = _mod_names(mods)
    return " + ".join(names) if names else "NM"


def mods_to_long(mods: Optional[int]) -> str:
    names = _mod_names(mods)
    return " + ".join(MOD_LONG_NAMES.get(name, name) for name in names) if names else "No Mod"


def mods_from_text(text: object) -> int:
    """Обратное преобразование 'HD + DT' / 'Hidden + Double Time' -> маска."""
    raw = str(text or "").strip()
    if not raw or raw.casefold() in ("nm", "no mod", "немоды"):
        return 0
    bits = {name: bit for bit, name in MOD_BITS}
    long_names = {
        long_name.casefold(): bits[short_name]
        for short_name, long_name in MOD_LONG_NAMES.items()
        if short_name in bits
    }
    value = 0
    normalized = (
        raw.replace("/", "|")
        .replace(",", "|")
        .replace("+", "|")
    )
    for chunk in normalized.split("|"):
        chunk = chunk.strip()
        if not chunk:
            continue
        upper = chunk.upper()
        if upper in bits:
            value |= bits[upper]
            continue
        lowered = chunk.casefold()
        if lowered in long_names:
            value |= long_names[lowered]
            continue
        remaining = lowered
        for long_name, bit in sorted(
            long_names.items(), key=lambda item: len(item[0]), reverse=True
        ):
            if long_name in remaining:
                value |= bit
                remaining = remaining.replace(long_name, " ")
        for token in remaining.split():
            value |= bits.get(token.upper(), 0)
    return value


def accuracy_percent(
    mode: int,
    c300: int,
    c100: int,
    c50: int,
    geki: int,
    katu: int,
    miss: int,
    mods: int = 0,
) -> float:
    """Точность в процентах по правилам режима (как в osu! stable)."""
    if mode == 1:
        total = c300 + c100 + miss
        if not total:
            return 0.0
        return round(100.0 * (2 * c300 + c100) / (2 * total), 4)
    if mode == 2:
        total = c300 + c100 + c50 + miss
        if not total:
            return 0.0
        return round(100.0 * (c300 + c100 + c50) / total, 4)
    if mode == 3:
        total = geki + c300 + katu + c100 + c50 + miss
        if not total:
            return 0.0
        perfect_weight = 61 if (int(mods) & (1 << 29)) else 60
        numerator = (
            perfect_weight * geki
            + 60 * c300
            + 40 * katu
            + 20 * c100
            + 10 * c50
        )
        return round(100.0 * numerator / (total * perfect_weight), 4)
    total = c300 + c100 + c50 + miss
    if not total:
        return 0.0
    return round(100.0 * (6 * c300 + 2 * c100 + c50) / (6 * total), 4)


def hit_rate_percent(
    mode: int,
    c300: int,
    c100: int,
    c50: int,
    geki: int,
    katu: int,
    miss: int,
) -> float:
    """Процент попаданий: все ноты, кроме промахов (без веса 100/50)."""
    hits = c300 + c100 + c50
    if mode == 3:
        hits += geki + katu
    total = hits + miss
    if not total:
        return 0.0
    return round(100.0 * hits / total, 4)


def is_hr(mods: int) -> bool:
    return bool(int(mods) & (1 << 4))


def is_ez(mods: int) -> bool:
    return bool(int(mods) & (1 << 1))


def effective_od(od: float, mods: int) -> float:
    value = float(od)
    if is_hr(mods):
        value *= 1.4
    elif is_ez(mods):
        value *= 0.5
    return max(0.0, min(10.0, value))


def hit300_window(od: float) -> float:
    return max(1.0, 80.0 - 6.0 * float(od))


def unstable_rate(errors: Sequence[int], mods: int = 0) -> Optional[float]:
    """UR как в osu!: стандартное отклонение ошибок × 10, с поправкой на скорость."""
    values = [int(value) for value in errors if -10_000 <= int(value) <= 10_000]
    if len(values) < 2:
        return None
    mean = sum(values) / len(values)
    variance = sum((value - mean) ** 2 for value in values) / len(values)
    ur = (variance ** 0.5) * 10.0
    names = mods_to_str(mods)
    if "NC" in names or "DT" in names:
        ur /= 1.5
    elif "HT" in names:
        ur *= 1.33
    return round(ur, 2)


_INV_SQRT2 = 1.0 / math.sqrt(2.0)


def _normal_cdf(value: float) -> float:
    return 0.5 * (1.0 + math.erf(value * _INV_SQRT2))


def _std_accuracy_for_sigma(od: float, sigma_ms: float) -> float:
    """Ожидаемая аккураси osu!std, если ошибки тайминга ~ N(0, sigma²)."""
    sigma = max(1e-6, float(sigma_ms))
    w300 = hit300_window(od)
    w100 = max(w300, 140.0 - 8.0 * od)
    w50 = max(w100, 200.0 - 10.0 * od)
    inv_s = _INV_SQRT2 / sigma
    e300 = math.erf(w300 * inv_s)
    e100 = math.erf(w100 * inv_s)
    e50 = math.erf(w50 * inv_s)
    return (200.0 * e300 + 50.0 * e100 + 50.0 * e50) / 3.0


@functools.lru_cache(maxsize=8192)
def _estimate_accuracy_od8_cached(
    source_od: float, accuracy: float, target_od: float
) -> float:
    if accuracy <= 0.0 or accuracy >= 100.0:
        return round(accuracy, 2)
    w300 = hit300_window(source_od)
    w100 = max(w300, 140.0 - 8.0 * source_od)
    w50 = max(w100, 200.0 - 10.0 * source_od)
    erf = math.erf
    inv_sqrt2 = _INV_SQRT2
    target_scaled = accuracy * 3.0
    low, high = 0.001, 100_000.0
    for _ in range(48):
        middle = (low + high) * 0.5
        inv_s = inv_sqrt2 / middle
        acc_scaled = (
            200.0 * erf(w300 * inv_s)
            + 50.0 * erf(w100 * inv_s)
            + 50.0 * erf(w50 * inv_s)
        )
        if acc_scaled > target_scaled:
            low = middle
        else:
            high = middle
    sigma = (low + high) * 0.5
    return round(_std_accuracy_for_sigma(target_od, sigma), 2)


def estimate_accuracy_od8(
    actual_od: Optional[float],
    actual_accuracy: Optional[float],
    mode: int = 0,
    target_od: float = 8.0,
) -> Optional[float]:
    """
    Оценка аккураси, если бы карта имела фиксированный OD (по умолчанию 8).

    Точные hit errors есть только у live-игр, поэтому для истории используется
    модель нормального распределения ошибок: подбираем sigma, при которой
    аккураси на реальном OD совпадает с записанной, и считаем аккураси
    на целевом OD. Это именно оценка (≈), а не пересчёт движка osu!.
    """
    if mode != 0 or actual_od is None or actual_accuracy is None:
        return None
    try:
        accuracy = max(0.0, min(100.0, float(actual_accuracy)))
        source_od = max(0.0, min(10.0, float(actual_od)))
        target = float(target_od)
    except (TypeError, ValueError):
        return None
    return _estimate_accuracy_od8_cached(
        round(source_od, 2), round(accuracy, 4), round(target, 2)
    )


def clean_text(text: Optional[str]) -> str:
    if not text:
        return ""
    return " ".join(str(text).replace("\r", " ").replace("\n", " ").split())


def format_day_short(day_iso: str, with_weekday: bool = False) -> str:
    try:
        d = date.fromisoformat(day_iso)
    except ValueError:
        return day_iso
    text = f"{d.day:02d}.{d.month:02d}.{d.year}"
    if with_weekday:
        text += f", {WEEKDAYS_SHORT[d.weekday()]}"
    return text


def format_day_long(day_iso: str) -> str:
    try:
        d = date.fromisoformat(day_iso)
    except ValueError:
        return day_iso
    return f"{d.day} {MONTHS_GENITIVE[d.month - 1]} {d.year}"


def format_duration_ms(milliseconds: Optional[int]) -> str:
    if not milliseconds or int(milliseconds) <= 0:
        return "—"
    seconds = int(milliseconds) // 1000
    return f"{seconds // 60:02d}:{seconds % 60:02d}"


def ticks_to_datetime(ticks: int) -> Optional[datetime]:
    """Ticks .NET (100 нс с 01.01.0001) -> локальная дата/время."""
    if ticks <= 0:
        return None
    try:
        dt = datetime(1, 1, 1) + timedelta(microseconds=ticks // 10)
    except (OverflowError, ValueError):
        return None
    if not (1900 <= dt.year <= 3000):
        return None
    return dt


_S_U16 = struct.Struct("<H").unpack_from
_S_I16 = struct.Struct("<h").unpack_from
_S_I32 = struct.Struct("<i").unpack_from
_S_I64 = struct.Struct("<q").unpack_from
_S_F32 = struct.Struct("<f").unpack_from
_S_F64 = struct.Struct("<d").unpack_from
_S_II = struct.Struct("<ii").unpack_from
_S_SCORE_FIELDS = struct.Struct("<HHHHHHiH?i").unpack_from
_DOTNET_BASE_DT = datetime(1, 1, 1)


class Reader:
    __slots__ = ("data", "pos", "size")

    def __init__(self, data: bytes):
        self.data = data
        self.pos = 0
        self.size = len(data)

    def _need(self, count: int) -> None:
        if count < 0 or self.pos + count > self.size:
            raise ParseError(f"файл обрывается на смещении {self.pos}")

    def u8(self) -> int:
        pos = self.pos
        if pos >= self.size:
            raise ParseError(f"файл обрывается на смещении {pos}")
        self.pos = pos + 1
        return self.data[pos]

    def u16(self) -> int:
        pos = self.pos
        if pos + 2 > self.size:
            raise ParseError(f"файл обрывается на смещении {pos}")
        self.pos = pos + 2
        return _S_U16(self.data, pos)[0]

    def i16(self) -> int:
        pos = self.pos
        if pos + 2 > self.size:
            raise ParseError(f"файл обрывается на смещении {pos}")
        self.pos = pos + 2
        return _S_I16(self.data, pos)[0]

    def i32(self) -> int:
        pos = self.pos
        if pos + 4 > self.size:
            raise ParseError(f"файл обрывается на смещении {pos}")
        self.pos = pos + 4
        return _S_I32(self.data, pos)[0]

    def i64(self) -> int:
        pos = self.pos
        if pos + 8 > self.size:
            raise ParseError(f"файл обрывается на смещении {pos}")
        self.pos = pos + 8
        return _S_I64(self.data, pos)[0]

    def f32(self) -> float:
        pos = self.pos
        if pos + 4 > self.size:
            raise ParseError(f"файл обрывается на смещении {pos}")
        self.pos = pos + 4
        return _S_F32(self.data, pos)[0]

    def f64(self) -> float:
        pos = self.pos
        if pos + 8 > self.size:
            raise ParseError(f"файл обрывается на смещении {pos}")
        self.pos = pos + 8
        return _S_F64(self.data, pos)[0]

    def boolean(self) -> bool:
        return self.u8() != 0

    def skip(self, count: int) -> None:
        pos = self.pos
        if count < 0 or pos + count > self.size:
            raise ParseError(f"файл обрывается на смещении {pos}")
        self.pos = pos + count

    def skip_string(self) -> None:
        data = self.data
        size = self.size
        pos = self.pos
        if pos >= size:
            raise ParseError(f"файл обрывается на смещении {pos}")
        marker = data[pos]
        pos += 1
        if marker == 0:
            self.pos = pos
            return
        if marker == 0x0B:
            length = 0
            shift = 0
            while True:
                if pos >= size:
                    raise ParseError(f"файл обрывается на смещении {pos}")
                b = data[pos]
                pos += 1
                length |= (b & 0x7F) << shift
                if not (b & 0x80):
                    break
                shift += 7
                if shift > 35:
                    raise ParseError("слишком длинная строка")
        else:
            length = marker
        if pos + length > size:
            raise ParseError(f"файл обрывается на смещении {pos}")
        self.pos = pos + length

    def string(self) -> str:
        data = self.data
        size = self.size
        pos = self.pos
        if pos >= size:
            raise ParseError(f"файл обрывается на смещении {pos}")
        marker = data[pos]
        pos += 1
        if marker == 0:
            self.pos = pos
            return ""
        if marker == 0x0B:
            length = 0
            shift = 0
            while True:
                if pos >= size:
                    raise ParseError(f"файл обрывается на смещении {pos}")
                b = data[pos]
                pos += 1
                length |= (b & 0x7F) << shift
                if not (b & 0x80):
                    break
                shift += 7
                if shift > 35:
                    raise ParseError("слишком длинная строка")
        else:
            length = marker
        end = pos + length
        if end > size:
            raise ParseError(f"файл обрывается на смещении {pos}")
        self.pos = end
        return data[pos:end].decode("utf-8", "replace")


@dataclass(frozen=True)
class PlayRecord:
    md5: str
    ticks: int
    played_at: str
    day: str
    score: int
    mods: int
    mode: int
    c300: int
    c100: int
    c50: int
    geki: int
    katu: int
    miss: int
    combo: int
    player: str
    online_score_id: int = 0


def parse_scores_db(path: os.PathLike) -> List[PlayRecord]:
    """
    Разбирает scores.db osu! stable. Проверено на версии 20261118.

    Формат записи:
      mode(u8), version(i32), md5, player, replay_md5,
      6 x count(u16), score(i32), combo(u16), perfect(bool), mods(i32),
      hp(string), date(ticks i64), replay_length(i32), [replay bytes],
      online_score_id(i64)
    """
    try:
        data = Path(path).read_bytes()
    except OSError as exc:
        raise SyncError(f"Не удалось прочитать scores.db: {exc}") from exc

    reader = Reader(data)
    plays: List[PlayRecord] = []
    try:
        version = reader.i32()
        beatmap_count = reader.i32()
        if not (0 < version < 10 ** 9) or not (0 <= beatmap_count <= 1_000_000):
            raise ParseError("неизвестный заголовок scores.db")

        for _ in range(beatmap_count):
            container_md5 = reader.string().strip().lower()
            score_count = reader.i32()
            if not (0 <= score_count <= 1_000_000):
                raise ParseError("неверное число результатов")

            for _ in range(score_count):
                mode = reader.u8()
                reader.skip(4)
                beatmap_md5 = reader.string().strip().lower() or container_md5
                player = reader.string()
                reader.skip_string()
                pos = reader.pos
                if pos + 23 > reader.size:
                    raise ParseError(f"файл обрывается на смещении {pos}")
                c300, c100, c50, geki, katu, miss, score, combo, _perf, mods = (
                    _S_SCORE_FIELDS(data, pos)
                )
                reader.pos = pos + 23
                reader.skip_string()
                ticks = reader.i64()
                replay_length = reader.i32()
                if replay_length > 0:
                    reader.skip(replay_length)
                online_score_id = reader.i64()

                if ticks <= 0 or not beatmap_md5:
                    continue
                try:
                    dt = _DOTNET_BASE_DT + timedelta(microseconds=ticks // 10)
                except (OverflowError, ValueError):
                    continue
                if not (1900 <= dt.year <= 3000):
                    continue

                day_str = f"{dt.year:04d}-{dt.month:02d}-{dt.day:02d}"
                played_at_str = f"{day_str} {dt.hour:02d}:{dt.minute:02d}:{dt.second:02d}"
                plays.append(PlayRecord(
                    md5=beatmap_md5,
                    ticks=ticks,
                    played_at=played_at_str,
                    day=day_str,
                    score=score,
                    mods=mods,
                    mode=mode,
                    c300=c300,
                    c100=c100,
                    c50=c50,
                    geki=geki,
                    katu=katu,
                    miss=miss,
                    combo=combo,
                    player=player,
                    online_score_id=online_score_id,
                ))
    except (struct.error, IndexError) as exc:
        raise ParseError(f"повреждён scores.db: {exc}") from exc

    return plays


@dataclass(frozen=True)
class BeatmapRecord:
    md5: str
    artist: str
    artist_u: str
    title: str
    title_u: str
    creator: str
    diff: str
    mode: int
    beatmap_id: int
    set_id: int
    folder: str
    osu_file: str
    od: Optional[float]
    ranked_status: int
    stars: Optional[float]
    total_time_ms: int = 0


@dataclass(frozen=True)
class LiveAttempt:
    """Попытка, собранная из памяти osu! (в том числе фейл/выход)."""
    md5: str
    ticks: int
    played_at: str
    day: str
    score: int
    mods: int
    mode: int
    c300: int
    c100: int
    c50: int
    geki: int
    katu: int
    miss: int
    combo: int
    player: str
    accuracy: float
    hit_rate: float
    ur: Optional[float]
    completed: int
    slider_breaks: int
    early_hits: int
    late_hits: int
    accuracy_od8: Optional[float] = None
    skin: str = ""
    duration_ms: int = 0
    end_reason: str = ""


def _entry_star(stars_by_mode: Sequence[Sequence[Tuple[int, float]]], mode: int) -> Optional[float]:
    if not (0 <= mode < len(stars_by_mode)):
        return None
    values = [value for mod_bit, value in stars_by_mode[mode] if mod_bit == 0 and value > 0]
    if not values:
        values = [value for _, value in stars_by_mode[mode] if value > 0]
    return float(max(values)) if values else None


def parse_osu_db(path: os.PathLike) -> Dict[str, BeatmapRecord]:
    """
    Разбирает osu!.db (современный формат osu! stable) и возвращает
    словарь md5 -> данные карты. Нужные поля сохраняются, остальные
    пропускаются, но прочитываются для правильного смещения.
    """
    try:
        data = Path(path).read_bytes()
    except OSError as exc:
        raise ParseError(f"Не удалось прочитать osu!.db: {exc}") from exc

    reader = Reader(data)
    result: Dict[str, BeatmapRecord] = {}

    try:
        version = reader.i32()
        folder_count = reader.i32()
        reader.skip(9)
        reader.skip_string()
        beatmap_count = reader.i32()

        if not (0 <= beatmap_count <= 1_000_000 and 0 <= folder_count <= 1_000_000):
            raise ParseError("неизвестный формат osu!.db")

        read_str = reader.string
        skip_str = reader.skip_string
        skip_n = reader.skip
        size = reader.size
        has_tail_5 = version >= 20140609

        for _ in range(beatmap_count):
            artist = read_str()
            artist_u = read_str()
            title = read_str()
            title_u = read_str()
            creator = read_str()
            diff = read_str()
            skip_str()
            md5 = read_str().strip().lower()
            osu_file = read_str()

            pos = reader.pos
            if pos + 39 > size:
                raise ParseError(f"файл обрывается на смещении {pos}")
            ranked_status = data[pos]
            od = _S_F32(data, pos + 27)[0]
            pos += 39

            star_zero = [0.0, 0.0, 0.0, 0.0]
            star_any = [0.0, 0.0, 0.0, 0.0]
            for mode_idx in range(4):
                if pos + 4 > size:
                    raise ParseError(f"файл обрывается на смещении {pos}")
                block_count = _S_I32(data, pos)[0]
                pos += 4
                if not (0 <= block_count <= 10_000):
                    raise ParseError("неверный блок рейтингов")
                sz = 0.0
                sa = 0.0
                for _ in range(block_count):
                    if pos + 6 > size:
                        raise ParseError(f"файл обрывается на смещении {pos}")
                    if data[pos] != 0x08:
                        raise ParseError("неизвестный блок рейтингов")
                    mod_bit = _S_I32(data, pos + 1)[0]
                    value_type = data[pos + 5]
                    pos += 6
                    if value_type in (0x0B, 0x0D):
                        if pos + 8 > size:
                            raise ParseError(f"файл обрывается на смещении {pos}")
                        value = _S_F64(data, pos)[0]
                        pos += 8
                    elif value_type == 0x0C:
                        if pos + 4 > size:
                            raise ParseError(f"файл обрывается на смещении {pos}")
                        value = _S_F32(data, pos)[0]
                        pos += 4
                    else:
                        raise ParseError("неизвестный тип рейтинга")
                    if value > 0.0:
                        if mod_bit == 0 and value > sz:
                            sz = value
                        if value > sa:
                            sa = value
                star_zero[mode_idx] = sz
                star_any[mode_idx] = sa

            if pos + 16 > size:
                raise ParseError(f"файл обрывается на смещении {pos}")
            total_time_ms = _S_I32(data, pos + 4)[0]
            timing_count = _S_I32(data, pos + 12)[0]
            pos += 16
            if not (0 <= timing_count <= 1_000_000):
                raise ParseError("неверное число тайминг-поинтов")
            pos += timing_count * 17
            if pos + 23 > size:
                raise ParseError(f"файл обрывается на смещении {pos}")
            beatmap_id, set_id = _S_II(data, pos)
            mode = data[pos + 22]
            reader.pos = pos + 23

            skip_str()
            skip_str()
            skip_n(2)
            skip_str()
            skip_n(10)
            folder = read_str()
            skip_n(18 if has_tail_5 else 13)

            if not md5:
                continue

            if 0 <= mode < 4:
                star_val = star_zero[mode] or star_any[mode]
                stars = float(star_val) if star_val > 0.0 else None
            else:
                stars = None

            result[md5] = BeatmapRecord(
                md5=md5,
                artist=artist,
                artist_u=artist_u,
                title=title,
                title_u=title_u,
                creator=creator,
                diff=diff,
                mode=mode,
                beatmap_id=beatmap_id,
                set_id=set_id,
                folder=folder,
                osu_file=osu_file,
                od=float(od),
                ranked_status=int(ranked_status),
                stars=stars,
                total_time_ms=int(total_time_ms),
            )
    except (struct.error, IndexError) as exc:
        raise ParseError(f"повреждён osu!.db: {exc}") from exc

    return result


SCHEMA = """
CREATE TABLE IF NOT EXISTS plays (
    id            INTEGER PRIMARY KEY,
    md5           TEXT    NOT NULL,
    ticks         INTEGER NOT NULL,
    played_at     TEXT    NOT NULL,
    day           TEXT    NOT NULL,
    score         INTEGER NOT NULL DEFAULT 0,
    mods          INTEGER NOT NULL DEFAULT 0,
    mode          INTEGER NOT NULL DEFAULT 0,
    c300          INTEGER NOT NULL DEFAULT 0,
    c100          INTEGER NOT NULL DEFAULT 0,
    c50           INTEGER NOT NULL DEFAULT 0,
    geki          INTEGER NOT NULL DEFAULT 0,
    katu          INTEGER NOT NULL DEFAULT 0,
    miss          INTEGER NOT NULL DEFAULT 0,
    combo         INTEGER NOT NULL DEFAULT 0,
    player        TEXT    NOT NULL DEFAULT '',
    skin          TEXT    NOT NULL DEFAULT '',
    duration_ms   INTEGER NOT NULL DEFAULT 0,
    accuracy      REAL,
    hit_rate      REAL,
    accuracy_od8  REAL,
    ur            REAL,
    pp            REAL,
    pp_checked    INTEGER NOT NULL DEFAULT 0,
    completed     INTEGER NOT NULL DEFAULT 1,
    end_reason    TEXT    NOT NULL DEFAULT '',
    source        TEXT    NOT NULL DEFAULT 'scores',
    score_ticks   INTEGER,
    online_score_id INTEGER NOT NULL DEFAULT 0,
    slider_breaks INTEGER NOT NULL DEFAULT 0,
    early_hits    INTEGER NOT NULL DEFAULT 0,
    late_hits     INTEGER NOT NULL DEFAULT 0,
    UNIQUE(md5, ticks)
);
CREATE INDEX IF NOT EXISTS idx_plays_day ON plays(day);
CREATE INDEX IF NOT EXISTS idx_plays_md5 ON plays(md5);
CREATE INDEX IF NOT EXISTS idx_plays_played_at ON plays(played_at);

CREATE TABLE IF NOT EXISTS beatmaps (
    md5        TEXT PRIMARY KEY,
    artist     TEXT NOT NULL DEFAULT '',
    artist_u   TEXT NOT NULL DEFAULT '',
    title      TEXT NOT NULL DEFAULT '',
    title_u    TEXT NOT NULL DEFAULT '',
    creator    TEXT NOT NULL DEFAULT '',
    diff       TEXT NOT NULL DEFAULT '',
    mode       INTEGER NOT NULL DEFAULT 0,
    beatmap_id INTEGER NOT NULL DEFAULT 0,
    set_id     INTEGER NOT NULL DEFAULT 0,
    folder     TEXT NOT NULL DEFAULT '',
    osu_file   TEXT NOT NULL DEFAULT '',
    od         REAL,
    ranked_status INTEGER NOT NULL DEFAULT 0,
    total_time_ms INTEGER NOT NULL DEFAULT 0,
    stars      REAL
);
CREATE INDEX IF NOT EXISTS idx_beatmaps_beatmap_id
    ON beatmaps(beatmap_id);
CREATE INDEX IF NOT EXISTS idx_beatmaps_set_id
    ON beatmaps(set_id);

CREATE TABLE IF NOT EXISTS profile_snapshots (
    id            INTEGER PRIMARY KEY,
    user_key      TEXT    NOT NULL DEFAULT '',
    user_id       TEXT    NOT NULL DEFAULT '',
    username      TEXT    NOT NULL DEFAULT '',
    avatar_url    TEXT    NOT NULL DEFAULT '',
    cover_url     TEXT    NOT NULL DEFAULT '',
    country_code  TEXT    NOT NULL DEFAULT '',
    team_id       INTEGER NOT NULL DEFAULT 0,
    team_name     TEXT    NOT NULL DEFAULT '',
    team_short_name TEXT  NOT NULL DEFAULT '',
    team_flag_url TEXT    NOT NULL DEFAULT '',
    mode          INTEGER NOT NULL DEFAULT 0,
    day           TEXT    NOT NULL,
    pp            REAL,
    global_rank   INTEGER,
    country_rank  INTEGER,
    accuracy      REAL,
    playcount     INTEGER,
    ranked_score  INTEGER,
    total_score   INTEGER,
    level         REAL,
    play_time     INTEGER,
    total_hits    INTEGER,
    maximum_combo INTEGER,
    count300      INTEGER,
    count100      INTEGER,
    count50       INTEGER,
    countmiss     INTEGER,
    grade_ss      INTEGER,
    grade_ssh     INTEGER,
    grade_s       INTEGER,
    grade_sh      INTEGER,
    grade_a       INTEGER,
    source        TEXT    NOT NULL DEFAULT '',
    fetched_at    TEXT    NOT NULL,
    UNIQUE(user_key, mode, day)
);
CREATE INDEX IF NOT EXISTS idx_profile_fetched
    ON profile_snapshots(fetched_at);

CREATE TABLE IF NOT EXISTS sessions (
    id         INTEGER PRIMARY KEY,
    day        TEXT    NOT NULL,
    started_at TEXT    NOT NULL,
    ended_at   TEXT,
    last_seen  TEXT    NOT NULL,
    player     TEXT    NOT NULL DEFAULT '',
    osu_pid    INTEGER NOT NULL DEFAULT 0
);
CREATE INDEX IF NOT EXISTS idx_sessions_day ON sessions(day);

CREATE TABLE IF NOT EXISTS monthly_playcounts (
    user_key   TEXT    NOT NULL DEFAULT '',
    month      TEXT    NOT NULL,
    count      INTEGER NOT NULL DEFAULT 0,
    fetched_at TEXT    NOT NULL DEFAULT '',
    PRIMARY KEY(user_key, month)
);

CREATE TABLE IF NOT EXISTS meta (
    key   TEXT PRIMARY KEY,
    value TEXT NOT NULL
);
"""

METADATA_SCHEMA_VERSION = "4"
DB_SCHEMA_VERSION = "6"


class PlayDB:
    def __init__(self, path: os.PathLike):
        self.path = Path(path)
        self.path.parent.mkdir(parents=True, exist_ok=True)
        self.conn = sqlite3.connect(str(self.path), timeout=30.0)
        self.conn.row_factory = sqlite3.Row
        self.conn.execute("PRAGMA auto_vacuum=INCREMENTAL")
        self.conn.execute("PRAGMA journal_mode=WAL")
        self.conn.execute("PRAGMA synchronous=NORMAL")
        self.conn.execute("PRAGMA busy_timeout=30000")
        self.conn.execute("PRAGMA wal_autocheckpoint=1000")
        self.conn.execute("PRAGMA journal_size_limit=8388608")
        self.conn.execute("PRAGMA temp_store=MEMORY")
        self.conn.execute("PRAGMA cache_size=-16000")
        migrated = False
        try:
            row = self.conn.execute(
                "SELECT value FROM meta WHERE key='db_schema_version'"
            ).fetchone()
            migrated = bool(row and str(row[0]) == DB_SCHEMA_VERSION)
        except sqlite3.Error:
            migrated = False
        if not migrated:
            self.conn.executescript(SCHEMA)
            self._migrate()
            self.conn.execute(
                "INSERT INTO meta(key, value) VALUES('db_schema_version', ?) "
                "ON CONFLICT(key) DO UPDATE SET value=excluded.value",
                (DB_SCHEMA_VERSION,),
            )
            self.conn.commit()
        self._refresh_active_plays()

    def _migrate(self) -> None:
        """Добавляет поля в базы, созданные старой версией программы."""
        play_columns = {
            "geki": "INTEGER NOT NULL DEFAULT 0",
            "katu": "INTEGER NOT NULL DEFAULT 0",
            "accuracy": "REAL",
            "hit_rate": "REAL",
            "accuracy_od8": "REAL",
            "ur": "REAL",
            "skin": "TEXT NOT NULL DEFAULT ''",
            "duration_ms": "INTEGER NOT NULL DEFAULT 0",
            "pp": "REAL",
            "pp_checked": "INTEGER NOT NULL DEFAULT 0",
            "completed": "INTEGER NOT NULL DEFAULT 1",
            "end_reason": "TEXT NOT NULL DEFAULT ''",
            "source": "TEXT NOT NULL DEFAULT 'scores'",
            "score_ticks": "INTEGER",
            "online_score_id": "INTEGER NOT NULL DEFAULT 0",
            "slider_breaks": "INTEGER NOT NULL DEFAULT 0",
            "early_hits": "INTEGER NOT NULL DEFAULT 0",
            "late_hits": "INTEGER NOT NULL DEFAULT 0",
        }
        existing = {
            str(row[1]) for row in self.conn.execute("PRAGMA table_info(plays)")
        }
        for name, declaration in play_columns.items():
            if name not in existing:
                self.conn.execute(f"ALTER TABLE plays ADD COLUMN {name} {declaration}")

        self.conn.execute(
            "UPDATE plays SET pp=NULL, pp_checked=1 "
            "WHERE (mods & 128) != 0 OR (mods & 8192) != 0"
        )
        self.conn.execute(
            "UPDATE plays SET pp=NULL, pp_checked=1 "
            "WHERE source LIKE 'replay%' AND completed = 0"
        )

        beatmap_columns = {
            "artist_u": "TEXT NOT NULL DEFAULT ''",
            "title_u": "TEXT NOT NULL DEFAULT ''",
            "osu_file": "TEXT NOT NULL DEFAULT ''",
            "od": "REAL",
            "ranked_status": "INTEGER NOT NULL DEFAULT 0",
            "total_time_ms": "INTEGER NOT NULL DEFAULT 0",
        }
        existing = {
            str(row[1]) for row in self.conn.execute("PRAGMA table_info(beatmaps)")
        }
        for name, declaration in beatmap_columns.items():
            if name not in existing:
                self.conn.execute(f"ALTER TABLE beatmaps ADD COLUMN {name} {declaration}")

        profile_columns = {
            "avatar_url": "TEXT NOT NULL DEFAULT ''",
            "cover_url": "TEXT NOT NULL DEFAULT ''",
            "country_code": "TEXT NOT NULL DEFAULT ''",
            "team_id": "INTEGER NOT NULL DEFAULT 0",
            "team_name": "TEXT NOT NULL DEFAULT ''",
            "team_short_name": "TEXT NOT NULL DEFAULT ''",
            "team_flag_url": "TEXT NOT NULL DEFAULT ''",
        }
        existing = {
            str(row[1])
            for row in self.conn.execute("PRAGMA table_info(profile_snapshots)")
        }
        for name, declaration in profile_columns.items():
            if name not in existing:
                self.conn.execute(
                    f"ALTER TABLE profile_snapshots ADD COLUMN {name} {declaration}"
                )

        session_columns = {
            "osu_pid": "INTEGER NOT NULL DEFAULT 0",
        }
        existing = {
            str(row[1]) for row in self.conn.execute("PRAGMA table_info(sessions)")
        }
        for name, declaration in session_columns.items():
            if name not in existing:
                self.conn.execute(
                    f"ALTER TABLE sessions ADD COLUMN {name} {declaration}"
                )

        self.split_sessions_by_day()

        self.conn.execute(
            "CREATE INDEX IF NOT EXISTS idx_plays_score_ticks ON plays(score_ticks)"
        )
        self.conn.execute(
            "CREATE INDEX IF NOT EXISTS idx_plays_player_md5 "
            "ON plays(player COLLATE NOCASE, md5, completed)"
        )
        self.conn.execute(
            "CREATE INDEX IF NOT EXISTS idx_plays_player_day "
            "ON plays(player COLLATE NOCASE, day)"
        )
        self.conn.execute(
            "CREATE INDEX IF NOT EXISTS idx_plays_pp_pending "
            "ON plays(pp_checked, mode) WHERE pp_checked = 0"
        )
        self.conn.execute(
            "CREATE INDEX IF NOT EXISTS idx_plays_live_unlinked "
            "ON plays(md5, day) WHERE source LIKE 'live%' AND score_ticks IS NULL"
        )

        rows = self.conn.execute(
            """SELECT id, mode, mods, c300, c100, c50, geki, katu, miss
               FROM plays WHERE accuracy IS NULL OR hit_rate IS NULL"""
        ).fetchall()
        if rows:
            updates = []
            for row in rows:
                accuracy = accuracy_percent(
                    int(row["mode"]), int(row["c300"]), int(row["c100"]),
                    int(row["c50"]), int(row["geki"]), int(row["katu"]),
                    int(row["miss"]), int(row["mods"]),
                )
                hit_rate = hit_rate_percent(
                    int(row["mode"]), int(row["c300"]), int(row["c100"]),
                    int(row["c50"]), int(row["geki"]), int(row["katu"]),
                    int(row["miss"]),
                )
                updates.append((accuracy, hit_rate, int(row["id"])))
            with self.conn:
                self.conn.executemany(
                    "UPDATE plays SET accuracy=?, hit_rate=? WHERE id=?",
                    updates,
                )

        local = self.most_common_player()
        if local:
            self.conn.execute(
                "UPDATE plays SET player=? WHERE player IS NULL OR player=''",
                (local,),
            )

    def total_size(self) -> int:
        total = 0
        for suffix in ("", "-wal", "-shm"):
            try:
                total += Path(str(self.path) + suffix).stat().st_size
            except OSError:
                pass
        return total

    def compact(self) -> int:
        """VACUUM + WAL checkpoint: сжимает файл и освобождает пустые страницы."""
        try:
            self.conn.commit()
            self.conn.execute("PRAGMA wal_checkpoint(TRUNCATE)")
            self.conn.execute("PRAGMA auto_vacuum=INCREMENTAL")
            self.conn.execute("VACUUM")
            self.conn.execute("PRAGMA optimize")
            self.conn.execute("PRAGMA wal_checkpoint(TRUNCATE)")
        except sqlite3.Error:
            pass
        return self.total_size()

    def close(self) -> None:
        try:
            self.conn.execute("PRAGMA wal_checkpoint(TRUNCATE)")
            self.conn.execute("PRAGMA incremental_vacuum")
        except sqlite3.Error:
            pass
        try:
            self.conn.close()
        except sqlite3.Error:
            pass


    def _live_candidates(self, min_day: str, max_day: str) -> Dict[str, List[Tuple[sqlite3.Row, Optional[float]]]]:
        rows = self.conn.execute(
            """SELECT id, md5, played_at, completed, c300, c100, c50, miss
               FROM plays
               WHERE source LIKE 'live%' AND score_ticks IS NULL
                 AND day BETWEEN date(?, '-1 day') AND date(?, '+1 day')""",
            (min_day, max_day),
        ).fetchall()
        result: Dict[str, List[Tuple[sqlite3.Row, Optional[float]]]] = {}
        for row in rows:
            try:
                ts: Optional[float] = datetime.strptime(
                    str(row["played_at"]), "%Y-%m-%d %H:%M:%S"
                ).timestamp()
            except ValueError:
                ts = None
            result.setdefault(str(row["md5"]), []).append((row, ts))
        return result

    def insert_plays(self, plays: Iterable[PlayRecord]) -> Tuple[int, int]:
        """Импортирует результаты scores.db. Возвращает (новых, дополненных)."""
        play_list = list(plays)
        if not play_list:
            return 0, 0

        min_day = min(p.day for p in play_list)
        max_day = max(p.day for p in play_list)
        live_by_md5 = self._live_candidates(min_day, max_day)

        existing_rows = self.conn.execute(
            "SELECT id, md5, ticks, score_ticks, online_score_id FROM plays"
        ).fetchall()
        existing_by_ticks = {
            (str(row["md5"]), int(row["ticks"])): row for row in existing_rows
        }
        existing_by_score_ticks = {
            (str(row["md5"]), int(row["score_ticks"])): row
            for row in existing_rows
            if row["score_ticks"] is not None
        }
        existing_ticks = set(existing_by_ticks)
        existing_score_ticks = set(existing_by_score_ticks)

        inserted = 0
        updated = 0
        rows = []
        online_updates = []
        with self.conn:
            for p in play_list:
                key = (p.md5, p.ticks)
                existing = existing_by_ticks.get(key)
                if existing is None:
                    existing = existing_by_score_ticks.get(key)
                if existing is not None:
                    if (
                        p.online_score_id
                        and not int(existing["online_score_id"] or 0)
                    ):
                        online_updates.append(
                            (p.online_score_id, int(existing["id"]))
                        )
                    continue

                accuracy = accuracy_percent(
                    p.mode, p.c300, p.c100, p.c50, p.geki, p.katu, p.miss, p.mods
                )
                hit_rate = hit_rate_percent(
                    p.mode, p.c300, p.c100, p.c50, p.geki, p.katu, p.miss
                )
                matched_entry = None
                candidates = live_by_md5.get(p.md5)
                if candidates:
                    for entry in candidates:
                        candidate = entry[0]
                        if (
                            int(candidate["c300"]) == p.c300
                            and int(candidate["c100"]) == p.c100
                            and int(candidate["c50"]) == p.c50
                            and int(candidate["miss"]) == p.miss
                        ):
                            matched_entry = entry
                            break
                    if matched_entry is None:
                        try:
                            p_ts = datetime.strptime(
                                p.played_at, "%Y-%m-%d %H:%M:%S"
                            ).timestamp()
                        except ValueError:
                            p_ts = None
                        if p_ts is not None:
                            best_delta = None
                            for entry in candidates:
                                candidate, c_ts = entry
                                if c_ts is None or not int(candidate["completed"]):
                                    continue
                                delta = abs(c_ts - p_ts)
                                if delta <= 60 and (best_delta is None or delta < best_delta):
                                    matched_entry = entry
                                    best_delta = delta

                if matched_entry is not None:
                    matched = matched_entry[0]
                    live_by_md5[p.md5].remove(matched_entry)
                    self.conn.execute(
                        """UPDATE plays SET
                               score=?, mods=?, mode=?, c300=?, c100=?, c50=?,
                               geki=?, katu=?, miss=?, combo=?, player=?,
                               accuracy=?, hit_rate=?, completed=1,
                               score_ticks=?,
                               online_score_id=COALESCE(NULLIF(?, 0), online_score_id),
                               source='live+scores'
                           WHERE id=?""",
                        (
                            p.score, p.mods, p.mode, p.c300, p.c100, p.c50,
                            p.geki, p.katu, p.miss, p.combo, p.player,
                            accuracy, hit_rate, p.ticks, p.online_score_id,
                            int(matched["id"]),
                        ),
                    )
                    existing_score_ticks.add(key)
                    updated += 1
                else:
                    rows.append((
                        p.md5, p.ticks, p.played_at, p.day, p.score, p.mods, p.mode,
                        p.c300, p.c100, p.c50, p.geki, p.katu, p.miss, p.combo,
                        p.player, accuracy, hit_rate, 1, "scores", p.ticks,
                        p.online_score_id,
                    ))
                    existing_ticks.add(key)

            if online_updates:
                self.conn.executemany(
                    """UPDATE plays SET online_score_id=?
                       WHERE id=? AND (online_score_id IS NULL
                                       OR online_score_id=0)""",
                    online_updates,
                )
            if rows:
                before = self.conn.total_changes
                self.conn.executemany(
                    """INSERT OR IGNORE INTO plays
                       (md5, ticks, played_at, day, score, mods, mode,
                        c300, c100, c50, geki, katu, miss, combo, player,
                        accuracy, hit_rate, completed, source, score_ticks,
                        online_score_id)
                       VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)""",
                    rows,
                )
                inserted = self.conn.total_changes - before
        return inserted, updated

    def insert_live_attempt(self, attempt: "LiveAttempt") -> Tuple[int, int]:
        """
        Добавляет попытку, замеченную по памяти osu!.
        Возвращает (новых, дополненных). Если результат уже есть в scores.db —
        дополняет его UR и причинами промахов вместо создания дубликата.
        """
        with self.conn:
            row = None
            if attempt.completed:
                row = self.conn.execute(
                    """SELECT id FROM plays
                       WHERE md5=? AND source='scores' AND ur IS NULL AND completed=1
                         AND c300=? AND c100=? AND c50=? AND miss=?
                         AND ABS(strftime('%s', played_at) - strftime('%s', ?)) <= 300
                       ORDER BY ABS(strftime('%s', played_at) - strftime('%s', ?))
                       LIMIT 1""",
                    (
                        attempt.md5, attempt.c300, attempt.c100, attempt.c50,
                        attempt.miss, attempt.played_at, attempt.played_at,
                    ),
                ).fetchone()
                if row is None:
                    row = self.conn.execute(
                        """SELECT id FROM plays
                           WHERE md5=? AND source='scores' AND ur IS NULL AND completed=1
                             AND ABS(strftime('%s', played_at) - strftime('%s', ?)) <= 30
                           ORDER BY ABS(strftime('%s', played_at) - strftime('%s', ?))
                           LIMIT 1""",
                        (attempt.md5, attempt.played_at, attempt.played_at),
                    ).fetchone()
            if row is not None:
                self.conn.execute(
                    """UPDATE plays SET ur=?, early_hits=?, late_hits=?,
                           slider_breaks=?, accuracy_od8=COALESCE(?, accuracy_od8),
                           skin=COALESCE(NULLIF(?, ''), skin),
                           duration_ms=COALESCE(NULLIF(?, 0), duration_ms),
                           end_reason=COALESCE(NULLIF(?, ''), end_reason),
                           source='live+scores'
                       WHERE id=?""",
                    (
                        attempt.ur, attempt.early_hits, attempt.late_hits,
                        attempt.slider_breaks, attempt.accuracy_od8,
                        attempt.skin, attempt.duration_ms, attempt.end_reason,
                        int(row["id"]),
                    ),
                )
                return 0, 1

            row = self.conn.execute(
                """SELECT id FROM plays
                   WHERE md5=? AND source LIKE 'live%'
                     AND c300=? AND c100=? AND c50=? AND miss=?
                     AND ABS(strftime('%s', played_at) - strftime('%s', ?)) <= 30
                   ORDER BY ABS(strftime('%s', played_at) - strftime('%s', ?))
                   LIMIT 1""",
                (
                    attempt.md5, attempt.c300, attempt.c100, attempt.c50,
                    attempt.miss, attempt.played_at, attempt.played_at,
                ),
            ).fetchone()
            if row is not None:
                self.conn.execute(
                    """UPDATE plays SET score=?, mods=?, mode=?, c300=?, c100=?,
                           c50=?, geki=?, katu=?, miss=?, combo=?, player=?,
                           accuracy=?, hit_rate=?, ur=?, completed=?, end_reason=?,
                           slider_breaks=?, early_hits=?, late_hits=?,
                           accuracy_od8=COALESCE(?, accuracy_od8),
                           skin=COALESCE(NULLIF(?, ''), skin),
                           duration_ms=COALESCE(NULLIF(?, 0), duration_ms)
                       WHERE id=?""",
                    (
                        attempt.score, attempt.mods, attempt.mode, attempt.c300,
                        attempt.c100, attempt.c50, attempt.geki, attempt.katu,
                        attempt.miss, attempt.combo, attempt.player,
                        attempt.accuracy, attempt.hit_rate, attempt.ur,
                        attempt.completed, attempt.end_reason,
                        attempt.slider_breaks,
                        attempt.early_hits, attempt.late_hits,
                        attempt.accuracy_od8, attempt.skin, attempt.duration_ms,
                        int(row["id"]),
                    ),
                )
                return 0, 1

            before = self.conn.total_changes
            self.conn.execute(
                """INSERT OR IGNORE INTO plays
                   (md5, ticks, played_at, day, score, mods, mode,
                    c300, c100, c50, geki, katu, miss, combo, player,
                    accuracy, hit_rate, ur, completed, end_reason, source,
                    slider_breaks, early_hits, late_hits, accuracy_od8, skin,
                    duration_ms)
                   VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 'live', ?, ?, ?, ?, ?, ?)""",
                (
                    attempt.md5, attempt.ticks, attempt.played_at, attempt.day,
                    attempt.score, attempt.mods, attempt.mode, attempt.c300,
                    attempt.c100, attempt.c50, attempt.geki, attempt.katu,
                    attempt.miss, attempt.combo, attempt.player,
                    attempt.accuracy, attempt.hit_rate, attempt.ur,
                    attempt.completed, attempt.end_reason, attempt.slider_breaks,
                    attempt.early_hits, attempt.late_hits, attempt.accuracy_od8,
                    attempt.skin, attempt.duration_ms,
                ),
            )
            return 1 if self.conn.total_changes > before else 0, 0

    def backup_to(self, folder: Path, keep: int = 3) -> Optional[Path]:
        """Делает согласованный бэкап SQLite и оставляет последние keep штук."""
        try:
            folder = Path(folder)
            folder.mkdir(parents=True, exist_ok=True)
            stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
            target = folder / f"play_log-{stamp}.db"
            suffix = 1
            while target.exists():
                suffix += 1
                target = folder / f"play_log-{stamp}-{suffix}.db"
            with sqlite3.connect(target) as destination:
                self.conn.backup(destination)
            backups = sorted(
                folder.glob("play_log-*.db"),
                key=lambda path: path.stat().st_mtime,
                reverse=True,
            )
            for old in backups[max(1, int(keep)):]:
                try:
                    old.unlink()
                except OSError:
                    pass
            return target
        except (OSError, sqlite3.Error):
            return None

    def _ensure_replay_beatmap(
        self, md5: str, record: Dict[str, object]
    ) -> None:
        """Заполняет карточку карты из имени .osr, если osu!.db её не знает."""
        artist = str(record.get("artist") or "").strip()
        title = str(record.get("title") or "").strip()
        diff = str(record.get("diff") or "").strip()
        beatmap_id = int(record.get("beatmap_id") or 0)
        if not artist and not title and not beatmap_id:
            return
        if not artist and not title:
            title = f"osu! #{beatmap_id}"
        mode = int(record.get("mode") or 0)
        self.conn.execute(
            """INSERT INTO beatmaps (
                   md5, artist, artist_u, title, title_u, creator, diff,
                   mode, beatmap_id, set_id, folder, osu_file, od,
                   ranked_status, total_time_ms, stars
               ) VALUES (?, ?, '', ?, '', '', ?, ?, ?, 0, '', '', NULL, 0, 0, NULL)
               ON CONFLICT(md5) DO UPDATE SET
                   artist=CASE WHEN trim(beatmaps.artist)=''
                               THEN excluded.artist ELSE beatmaps.artist END,
                   title=CASE WHEN trim(beatmaps.title)=''
                              THEN excluded.title ELSE beatmaps.title END,
                   diff=CASE WHEN trim(beatmaps.diff)=''
                             THEN excluded.diff ELSE beatmaps.diff END,
                   beatmap_id=CASE WHEN beatmaps.beatmap_id=0
                                   THEN excluded.beatmap_id
                                   ELSE beatmaps.beatmap_id END""",
            (md5, artist, title, diff, mode, beatmap_id),
        )

    def import_replays(self, records: Iterable[Dict[str, object]]) -> int:
        """Добавляет метаданные .osr в plays как обычные результаты."""
        imported = 0
        records = list(records)
        known_meta: set = set()
        md5s = list(dict.fromkeys(
            md5 for md5 in (
                str(record.get("md5") or "").strip().lower()
                for record in records
            ) if md5
        ))
        for start in range(0, len(md5s), 500):
            chunk = md5s[start:start + 500]
            placeholders = ",".join("?" * len(chunk))
            known_meta.update(
                str(row[0])
                for row in self.conn.execute(
                    f"""SELECT md5 FROM beatmaps
                        WHERE md5 IN ({placeholders})
                          AND (trim(artist)<>'' OR trim(title)<>'')""",
                    chunk,
                )
            )
        try:
            target_od = float(self.get_meta("target_od", "8") or 8)
        except (TypeError, ValueError):
            target_od = 8.0
        with self.conn:
            for record in records:
                md5 = str(record.get("md5") or "").strip().lower()
                ticks = int(record.get("ticks") or 0)
                score = int(record.get("score") or 0)
                if not md5 or ticks <= 0 or score <= 0:
                    continue
                if md5 not in known_meta:
                    self._ensure_replay_beatmap(md5, record)
                played_at = str(record.get("played_at") or "")
                day = str(record.get("day") or "")
                if not played_at or not day:
                    continue
                mode = int(record.get("mode") or 0)
                mods = int(record.get("mods") or 0)
                c300 = int(record.get("c300") or 0)
                c100 = int(record.get("c100") or 0)
                c50 = int(record.get("c50") or 0)
                geki = int(record.get("geki") or 0)
                katu = int(record.get("katu") or 0)
                miss = int(record.get("miss") or 0)
                accuracy = accuracy_percent(
                    mode, c300, c100, c50, geki, katu, miss, mods
                )
                hit_rate = hit_rate_percent(
                    mode, c300, c100, c50, geki, katu, miss
                )
                od = record.get("od")
                if od is None:
                    beatmap_row = self.conn.execute(
                        "SELECT od FROM beatmaps WHERE md5=?", (md5,)
                    ).fetchone()
                    od = beatmap_row[0] if beatmap_row else None
                accuracy_od8 = estimate_accuracy_od8(
                    od, accuracy, mode, target_od
                )
                duration_ms = int(record.get("duration_ms") or 0)
                completed = int(record.get("completed", 1) or 0)
                end_reason = str(
                    record.get("end_reason") or "completed"
                )
                pp_checked = 1 if (
                    not completed
                    or (mods & 128) != 0
                    or (mods & 8192) != 0
                ) else 0
                cursor = self.conn.execute(
                    """INSERT INTO plays (
                           md5, ticks, played_at, day, score, mods, mode,
                           c300, c100, c50, geki, katu, miss, combo,
                           player, skin, duration_ms, accuracy, hit_rate,
                           accuracy_od8, ur, pp, pp_checked, completed,
                           end_reason, source, score_ticks, online_score_id,
                           slider_breaks, early_hits, late_hits
                       ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?,
                                 ?, '', ?, ?, ?, ?, NULL, NULL, ?, ?,
                                 ?, 'replay', ?, 0, 0, 0, 0)
                       ON CONFLICT(md5, ticks) DO UPDATE SET
                           duration_ms=excluded.duration_ms,
                           completed=excluded.completed,
                           end_reason=excluded.end_reason,
                           pp=CASE
                               WHEN excluded.completed=0
                                    OR (excluded.mods & 128) != 0
                                    OR (excluded.mods & 8192) != 0
                               THEN NULL ELSE plays.pp END,
                           pp_checked=CASE
                               WHEN excluded.completed=0
                                    OR (excluded.mods & 128) != 0
                                    OR (excluded.mods & 8192) != 0
                               THEN 1
                               WHEN plays.pp IS NULL THEN 0
                               ELSE plays.pp_checked END
                       WHERE plays.source LIKE 'replay%'""",
                    (
                        md5, ticks, played_at, day, score, mods, mode,
                        c300, c100, c50, geki, katu, miss,
                        int(record.get("combo") or 0),
                        str(record.get("player") or ""),
                        duration_ms,
                        accuracy, hit_rate, accuracy_od8,
                        pp_checked, completed, end_reason,
                        ticks,
                    ),
                )
                if cursor.rowcount:
                    imported += 1
        return imported

    def set_pp(self, play_id: int, pp: Optional[float]) -> None:
        with self.conn:
            self.conn.execute(
                "UPDATE plays SET pp=?, pp_checked=1 WHERE id=?",
                (pp, int(play_id)),
            )

    def set_pp_batch(self, updates: Sequence[Tuple[Optional[float], int]]) -> None:
        if not updates:
            return
        with self.conn:
            self.conn.executemany(
                "UPDATE plays SET pp=?, pp_checked=1 WHERE id=?",
                updates,
            )

    def pending_pp(self, limit: int = 200) -> List[sqlite3.Row]:
        return self.conn.execute(
            """SELECT p.id, p.md5, p.mods, p.mode, p.combo, p.c300, p.c100,
                      p.c50, p.geki, p.katu, p.miss, p.accuracy, p.score,
                      p.source, p.completed, b.folder, b.osu_file
               FROM plays p
               LEFT JOIN beatmaps b ON b.md5 = p.md5
               WHERE p.pp_checked = 0 AND p.mode = 0
                 AND (p.mods & 128) = 0 AND (p.mods & 8192) = 0
                 AND NOT (p.source LIKE 'replay%' AND p.completed = 0)
               LIMIT ?""",
            (int(limit),),
        ).fetchall()

    def pending_pp_for_map(self, md5: str) -> List[sqlite3.Row]:
        return self.conn.execute(
            """SELECT p.id, p.md5, p.mods, p.mode, p.combo, p.c300, p.c100,
                      p.c50, p.geki, p.katu, p.miss, p.accuracy, p.score,
                      p.source, p.completed, b.folder, b.osu_file
               FROM plays p
               LEFT JOIN beatmaps b ON b.md5 = p.md5
               WHERE p.md5 = ? AND (p.pp_checked = 0 OR p.pp IS NULL)
                 AND p.mode = 0
                 AND (p.mods & 128) = 0 AND (p.mods & 8192) = 0
                 AND NOT (p.source LIKE 'replay%' AND p.completed = 0)
               ORDER BY p.id""",
            (str(md5),),
        ).fetchall()

    def mark_pp_checked(self, play_id: int) -> None:
        with self.conn:
            self.conn.execute(
                "UPDATE plays SET pp_checked=1 WHERE id=?", (int(play_id),)
            )

    def backfill_od8(self, target_od: Optional[float] = None) -> int:
        """Оценивает аккураси при фиксированном OD для всех std-записей."""
        if target_od is None:
            try:
                target_od = float(self.get_meta("target_od", "8") or 8)
            except (TypeError, ValueError):
                target_od = 8.0
        rows = self.conn.execute(
            """SELECT p.id, p.mode, p.mods, p.accuracy, p.c300, p.c100,
                      p.c50, p.geki, p.katu, p.miss, b.od
               FROM plays p
               JOIN beatmaps b ON b.md5 = p.md5
               WHERE p.accuracy_od8 IS NULL AND p.mode = 0 AND b.od IS NOT NULL"""
        ).fetchall()
        if not rows:
            return 0
        updates = []
        for row in rows:
            accuracy = row["accuracy"]
            if accuracy is None:
                accuracy = accuracy_percent(
                    int(row["mode"]), int(row["c300"]), int(row["c100"]),
                    int(row["c50"]), int(row["geki"]), int(row["katu"]),
                    int(row["miss"]), int(row["mods"]),
                )
            od = effective_od(float(row["od"]), int(row["mods"]))
            value = estimate_accuracy_od8(od, accuracy, int(row["mode"]), target_od)
            updates.append((value, int(row["id"])))
        with self.conn:
            self.conn.executemany(
                "UPDATE plays SET accuracy_od8=? WHERE id=?", updates
            )
        return len(updates)

    def reset_accuracy_od8(self) -> None:
        with self.conn:
            self.conn.execute("UPDATE plays SET accuracy_od8=NULL")

    def upsert_beatmaps(self, beatmaps: Iterable[BeatmapRecord]) -> None:
        rows = [
            (b.md5, b.artist, b.artist_u, b.title, b.title_u, b.creator,
             b.diff, b.mode, b.beatmap_id, b.set_id, b.folder, b.osu_file,
             b.od, b.ranked_status, b.total_time_ms, b.stars)
            for b in beatmaps
        ]
        if not rows:
            return
        with self.conn:
            self.conn.executemany(
                """INSERT INTO beatmaps
                   (md5, artist, artist_u, title, title_u, creator, diff,
                    mode, beatmap_id, set_id, folder, osu_file, od,
                    ranked_status, total_time_ms, stars)
                   VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                   ON CONFLICT(md5) DO UPDATE SET
                       artist=excluded.artist,
                       artist_u=excluded.artist_u,
                       title=excluded.title,
                       title_u=excluded.title_u,
                       creator=excluded.creator,
                       diff=excluded.diff,
                       mode=excluded.mode,
                       beatmap_id=excluded.beatmap_id,
                       set_id=excluded.set_id,
                       folder=excluded.folder,
                       osu_file=excluded.osu_file,
                       od=excluded.od,
                       ranked_status=excluded.ranked_status,
                       total_time_ms=excluded.total_time_ms,
                       stars=excluded.stars""",
                rows,
            )

    def get_meta(self, key: str, default: str = "") -> str:
        row = self.conn.execute("SELECT value FROM meta WHERE key=?", (key,)).fetchone()
        return row["value"] if row else default

    def set_meta(self, key: str, value: str) -> None:
        with self.conn:
            self.conn.execute(
                "INSERT INTO meta(key, value) VALUES(?, ?) "
                "ON CONFLICT(key) DO UPDATE SET value=excluded.value",
                (key, value),
            )

    def most_common_player(self) -> str:
        row = self.conn.execute(
            """SELECT player FROM plays
               WHERE player IS NOT NULL AND player <> ''
               GROUP BY player ORDER BY COUNT(*) DESC LIMIT 1"""
        ).fetchone()
        return str(row[0]) if row else ""

    def get_player_filter(self) -> str:
        return self.get_meta("player_filter", "")

    def set_player_filter(self, name: str) -> None:
        self.set_meta("player_filter", name or "")
        self._refresh_active_plays()

    def _refresh_active_plays(self) -> None:
        """Создаёт временное представление active_plays с фильтром по нику."""
        name = self.get_meta("player_filter", "").strip()
        self.conn.execute("DROP VIEW IF EXISTS temp.active_plays")
        if name:
            escaped = name.replace("'", "''")
            where = f"WHERE player COLLATE NOCASE = '{escaped}'"
        else:
            where = ""
        self.conn.execute(
            f"CREATE TEMP VIEW active_plays AS SELECT * FROM plays {where}"
        )
        self.conn.commit()


    def save_profile_snapshot(self, snapshot: Dict[str, object]) -> None:
        """Сохраняет дневной снимок статистики профиля osu!."""
        def number(key: str) -> Optional[float]:
            value = snapshot.get(key)
            if value is None or value == "":
                return None
            try:
                return float(value)
            except (TypeError, ValueError):
                return None

        def integer(key: str) -> Optional[int]:
            value = number(key)
            return int(value) if value is not None else None

        username = str(snapshot.get("username") or "").strip()
        user_id = str(snapshot.get("user_id") or "").strip()
        user_key = str(snapshot.get("user_key") or "").strip()
        if not user_key:
            user_key = username.casefold() or user_id or "local"
        fetched_at = str(
            snapshot.get("fetched_at")
            or datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        )
        if len(fetched_at) >= 10:
            day = str(snapshot.get("day") or fetched_at[:10])
        else:
            day = str(snapshot.get("day") or date.today().isoformat())
        try:
            mode = int(snapshot.get("mode") or 0)
        except (TypeError, ValueError):
            mode = 0

        grades = snapshot.get("grade_counts")
        if not isinstance(grades, dict):
            grades = {}

        def grade(key: str) -> Optional[int]:
            value = grades.get(key)
            if value is None:
                value = snapshot.get(f"grade_{key}")
            try:
                return int(value) if value is not None else None
            except (TypeError, ValueError):
                return None

        values = (
            user_key, user_id, username, str(snapshot.get("avatar_url") or ""),
            str(snapshot.get("cover_url") or ""),
            str(snapshot.get("country_code") or "").upper(),
            integer("team_id") or 0,
            str(snapshot.get("team_name") or ""),
            str(snapshot.get("team_short_name") or ""),
            str(snapshot.get("team_flag_url") or ""),
            mode, day,
            number("pp"), integer("global_rank"), integer("country_rank"),
            number("accuracy"), integer("playcount"), integer("ranked_score"),
            integer("total_score"), number("level"), integer("play_time"),
            integer("total_hits"), integer("maximum_combo"),
            integer("count300"), integer("count100"), integer("count50"),
            integer("countmiss"),
            grade("ss"), grade("ssh"), grade("s"), grade("sh"), grade("a"),
            str(snapshot.get("source") or ""), fetched_at,
        )
        with self.conn:
            self.conn.execute(
                """INSERT INTO profile_snapshots
                   (user_key, user_id, username, avatar_url, cover_url,
                    country_code, team_id, team_name, team_short_name,
                    team_flag_url, mode, day, pp, global_rank, country_rank,
                    accuracy, playcount, ranked_score, total_score, level,
                    play_time, total_hits, maximum_combo, count300, count100,
                    count50, countmiss, grade_ss, grade_ssh, grade_s, grade_sh,
                    grade_a, source, fetched_at)
                   VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?,
                           ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?,
                           ?, ?)
                   ON CONFLICT(user_key, mode, day) DO UPDATE SET
                       user_id=excluded.user_id,
                       username=excluded.username,
                       avatar_url=excluded.avatar_url,
                       cover_url=excluded.cover_url,
                       country_code=excluded.country_code,
                       team_id=excluded.team_id,
                       team_name=excluded.team_name,
                       team_short_name=excluded.team_short_name,
                       team_flag_url=excluded.team_flag_url,
                       pp=excluded.pp,
                       global_rank=excluded.global_rank,
                       country_rank=excluded.country_rank,
                       accuracy=excluded.accuracy,
                       playcount=excluded.playcount,
                       ranked_score=excluded.ranked_score,
                       total_score=excluded.total_score,
                       level=excluded.level,
                       play_time=excluded.play_time,
                       total_hits=excluded.total_hits,
                       maximum_combo=excluded.maximum_combo,
                       count300=excluded.count300,
                       count100=excluded.count100,
                       count50=excluded.count50,
                       countmiss=excluded.countmiss,
                       grade_ss=excluded.grade_ss,
                       grade_ssh=excluded.grade_ssh,
                       grade_s=excluded.grade_s,
                       grade_sh=excluded.grade_sh,
                       grade_a=excluded.grade_a,
                       source=excluded.source,
                       fetched_at=excluded.fetched_at""",
                values,
            )

    def latest_profile_snapshot(self, user: str = "") -> Optional[Dict[str, object]]:
        user = str(user or "").strip()
        if user:
            row = self.conn.execute(
                """SELECT * FROM profile_snapshots
                   WHERE user_key = ? OR user_id = ?
                   ORDER BY fetched_at DESC, id DESC LIMIT 1""",
                (user.casefold(), user),
            ).fetchone()
        else:
            row = self.conn.execute(
                """SELECT * FROM profile_snapshots
                   ORDER BY fetched_at DESC, id DESC LIMIT 1"""
            ).fetchone()
        return dict(row) if row else None

    def profile_history(self, limit: int = 400) -> List[Dict[str, object]]:
        rows = self.conn.execute(
            """SELECT * FROM (
                   SELECT * FROM profile_snapshots
                   ORDER BY fetched_at DESC, id DESC LIMIT ?
               ) ORDER BY fetched_at ASC, id ASC""",
            (max(1, int(limit)),),
        ).fetchall()
        return [dict(row) for row in rows]


    def split_sessions_by_day(self) -> None:
        """Делит старые завершённые сессии по календарным дням.

        Сессия, начатая вечером и законченная после полуночи, раньше
        целиком относилась к дню старта. Разбиваем её на части, чтобы
        игры каждого дня попадали в свой день.
        """
        rows = self.conn.execute(
            """SELECT * FROM sessions
               WHERE ended_at IS NOT NULL
                 AND substr(ended_at, 1, 10) != day"""
        ).fetchall()
        for row in rows:
            start_day = str(row["day"] or "")[:10]
            ended = str(row["ended_at"] or "")
            end_day = ended[:10]
            if len(start_day) != 10 or len(end_day) != 10 or end_day <= start_day:
                continue
            first_end = f"{start_day} 23:59:59"
            self.conn.execute(
                "UPDATE sessions SET ended_at=?, last_seen=? WHERE id=?",
                (first_end, first_end, int(row["id"])),
            )
            day_cursor = date.fromisoformat(start_day) + timedelta(days=1)
            end_date = date.fromisoformat(end_day)
            while day_cursor <= end_date:
                day_text = day_cursor.isoformat()
                if day_cursor == end_date:
                    segment_end = ended
                    segment_seen = str(row["last_seen"] or ended)
                else:
                    segment_end = f"{day_text} 23:59:59"
                    segment_seen = segment_end
                self.conn.execute(
                    """INSERT INTO sessions
                       (day, started_at, ended_at, last_seen, player, osu_pid)
                       VALUES (?, ?, ?, ?, ?, ?)""",
                    (
                        day_text,
                        f"{day_text} 00:00:00",
                        segment_end,
                        segment_seen,
                        str(row["player"] or ""),
                        int(row["osu_pid"] or 0),
                    ),
                )
                day_cursor += timedelta(days=1)
        if rows:
            self.conn.commit()

    def start_session(
        self, started_at: str, player: str = "", osu_pid: int = 0
    ) -> int:
        day = str(started_at or "")[:10] or date.today().isoformat()
        with self.conn:
            cursor = self.conn.execute(
                """INSERT INTO sessions
                   (day, started_at, ended_at, last_seen, player, osu_pid)
                   VALUES (?, ?, NULL, ?, ?, ?)""",
                (day, started_at, started_at, player or "", int(osu_pid or 0)),
            )
        return int(cursor.lastrowid or 0)

    def latest_open_session(self) -> Optional[Dict[str, object]]:
        row = self.conn.execute(
            """SELECT * FROM sessions WHERE ended_at IS NULL
               ORDER BY last_seen DESC, id DESC LIMIT 1"""
        ).fetchone()
        return dict(row) if row else None

    def resume_session(
        self, session_id: int, osu_pid: int, seen_at: str
    ) -> None:
        with self.conn:
            self.conn.execute(
                """UPDATE sessions SET last_seen=?, osu_pid=?
                   WHERE id=? AND ended_at IS NULL""",
                (seen_at, int(osu_pid or 0), int(session_id)),
            )

    def touch_session(self, session_id: int, seen_at: str) -> None:
        with self.conn:
            self.conn.execute(
                "UPDATE sessions SET last_seen=? WHERE id=?",
                (seen_at, int(session_id)),
            )

    def end_session(self, session_id: int, ended_at: str) -> None:
        with self.conn:
            self.conn.execute(
                """UPDATE sessions SET ended_at=?, last_seen=?
                   WHERE id=? AND ended_at IS NULL""",
                (ended_at, ended_at, int(session_id)),
            )

    def close_open_sessions(self, ended_at: str) -> None:
        with self.conn:
            self.conn.execute(
                """UPDATE sessions SET ended_at=?, last_seen=?
                   WHERE ended_at IS NULL""",
                (ended_at, ended_at),
            )

    def close_stale_sessions(self, keep_id: int = 0) -> None:
        """Закрывает сессии, оставшиеся от прошлого запуска трекера."""
        with self.conn:
            self.conn.execute(
                """UPDATE sessions
                   SET ended_at=COALESCE(last_seen, datetime('now', 'localtime'))
                   WHERE ended_at IS NULL AND id != ?""",
                (int(keep_id or 0),),
            )
        self.split_sessions_by_day()

    def day_sessions(self, day: str) -> List[Dict[str, object]]:
        rows = self.conn.execute(
            """SELECT s.*,
                      (SELECT COUNT(*) FROM plays p
                       WHERE p.played_at >= s.started_at
                         AND p.played_at <= CASE
                               WHEN s.ended_at IS NOT NULL THEN s.ended_at
                               ELSE datetime('now', 'localtime')
                             END
                      ) AS plays
               FROM sessions s WHERE s.day=?
               ORDER BY s.started_at""",
            (day,),
        ).fetchall()
        return [dict(row) for row in rows]

    def session_stamp(self) -> Tuple[int, int, int]:
        row = self.conn.execute(
            """SELECT COUNT(*) AS total,
                      COALESCE(MAX(id), 0) AS last_id,
                      COALESCE(SUM(CASE WHEN ended_at IS NULL THEN 1 ELSE 0 END),
                               0) AS open_count
               FROM sessions"""
        ).fetchone()
        if row is None:
            return (0, 0, 0)
        return (
            int(row["total"] or 0),
            int(row["last_id"] or 0),
            int(row["open_count"] or 0),
        )

    def session_maps(self, session_id: int) -> List[Dict[str, object]]:
        session = self.conn.execute(
            "SELECT * FROM sessions WHERE id=?", (int(session_id),)
        ).fetchone()
        if session is None:
            return []
        started = str(session["started_at"] or "")
        ended = str(session["ended_at"] or "")
        if ended:
            end = ended
        else:
            end = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        rows = self.conn.execute(
            """SELECT p.md5,
                      COUNT(*) AS plays,
                      SUM(CASE WHEN p.completed = 0 THEN 1 ELSE 0 END) AS failed,
                      SUM(p.miss) AS misses,
                      COUNT(DISTINCT p.mods) AS mods_variants,
                      MIN(p.mods) AS mods_one,
                      GROUP_CONCAT(DISTINCT p.mods) AS mods_list,
                      ROUND(AVG(p.accuracy), 2) AS avg_accuracy,
                      ROUND(AVG(p.accuracy_od8), 2) AS avg_accuracy_od8,
                      ROUND(AVG(p.hit_rate), 2) AS avg_hit_rate,
                      ROUND(AVG(p.ur), 2) AS avg_ur,
                      ROUND(MAX(CASE WHEN p.completed = 1 THEN p.pp END), 2)
                          AS best_pp,
                      ROUND(MAX(CASE WHEN p.completed = 0 THEN p.pp END), 2)
                          AS fail_pp,
                      MAX(p.combo) AS best_combo,
                      MAX(p.played_at) AS last_played,
                      b.artist, b.title, b.diff, b.mode, b.stars,
                      b.ranked_status
               FROM active_plays p
               LEFT JOIN beatmaps b ON b.md5 = p.md5
               WHERE p.played_at >= ? AND p.played_at <= ?
               GROUP BY p.md5
               ORDER BY plays DESC, last_played DESC""",
            (started, end),
        ).fetchall()
        return [dict(row) for row in rows]

    def today_plays_stamp(self, day: str) -> Tuple[int, int]:
        row = self.conn.execute(
            """SELECT COUNT(*) AS total,
                      COALESCE(MAX(id), 0) AS last_id
               FROM active_plays WHERE day=?""",
            (str(day or ""),),
        ).fetchone()
        if row is None:
            return (0, 0)
        return (int(row["total"] or 0), int(row["last_id"] or 0))

    def save_monthly_playcounts(
        self,
        user_key: str,
        rows: Iterable[object],
        fetched_at: str = "",
    ) -> int:
        """Сохраняет полную историю «игр по месяцам» с сайта osu!."""
        key = str(user_key or "").strip() or "local"
        stamp = fetched_at or datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        values: List[Tuple[str, int]] = []
        seen = set()
        for item in rows:
            if isinstance(item, dict):
                raw_month = item.get("start_date") or item.get("month") or ""
                raw_count = item.get("count")
            else:
                try:
                    raw_month, raw_count = item
                except (TypeError, ValueError):
                    continue
            month = str(raw_month or "")[:7]
            if len(month) != 7 or month[4] != "-":
                continue
            try:
                count = int(raw_count or 0)
            except (TypeError, ValueError):
                count = 0
            if month in seen:
                continue
            seen.add(month)
            values.append((month, max(0, count)))
        with self.conn:
            self.conn.execute(
                "DELETE FROM monthly_playcounts WHERE user_key=?", (key,)
            )
            if values:
                self.conn.executemany(
                    """INSERT INTO monthly_playcounts
                       (user_key, month, count, fetched_at)
                       VALUES (?, ?, ?, ?)""",
                    [(key, month, count, stamp) for month, count in values],
                )
        return len(values)

    def official_monthly_counts(self, user_key: str = "") -> Dict[str, int]:
        key = str(user_key or "").strip()
        if not key:
            row = self.conn.execute(
                """SELECT user_key FROM profile_snapshots
                   ORDER BY fetched_at DESC, id DESC LIMIT 1"""
            ).fetchone()
            key = str(row["user_key"]) if row else ""
        if not key:
            return {}
        rows = self.conn.execute(
            """SELECT month, count FROM monthly_playcounts
               WHERE user_key=? ORDER BY month""",
            (key,),
        ).fetchall()
        return {str(row["month"]): int(row["count"] or 0) for row in rows}


    def total_plays(self) -> int:
        return int(self.conn.execute("SELECT COUNT(*) FROM active_plays").fetchone()[0])

    def days(self) -> List[sqlite3.Row]:
        return self.conn.execute(
            """SELECT p.day,
                      COUNT(*) AS plays,
                      COUNT(DISTINCT p.md5) AS maps,
                      SUM(CASE WHEN p.completed = 0 THEN 1 ELSE 0 END) AS failed,
                      ROUND(AVG(p.accuracy), 2) AS avg_accuracy,
                      ROUND(AVG(p.accuracy_od8), 2) AS avg_accuracy_od8,
                      ROUND(AVG(p.hit_rate), 2) AS avg_hit_rate,
                      ROUND(AVG(p.ur), 2) AS avg_ur,
                      ROUND(AVG(CASE WHEN p.completed = 1
                                     THEN p.accuracy END), 2) AS completed_accuracy,
                      ROUND(AVG(CASE WHEN p.completed = 1
                                     THEN p.hit_rate END), 2) AS completed_hit_rate,
                      ROUND(AVG(CASE WHEN p.completed = 1
                                     THEN p.ur END), 2) AS completed_ur,
                      ROUND(MAX(p.pp), 2) AS best_pp,
                      (SELECT COUNT(*) FROM sessions s
                       WHERE s.day = p.day) AS sessions
               FROM active_plays p
               GROUP BY p.day ORDER BY p.day DESC"""
        ).fetchall()

    def day_maps(self, day: str) -> List[sqlite3.Row]:
        return self.conn.execute(
            """SELECT p.md5,
                      COUNT(*) AS plays,
                      SUM(CASE WHEN p.completed = 0 THEN 1 ELSE 0 END) AS failed,
                      MAX(p.played_at) AS last_played,
                      COUNT(DISTINCT p.mods) AS mods_variants,
                      MIN(p.mods) AS mods_one,
                      GROUP_CONCAT(DISTINCT p.mods) AS mods_list,
                      ROUND(AVG(p.accuracy), 2) AS avg_accuracy,
                      ROUND(AVG(p.accuracy_od8), 2) AS avg_accuracy_od8,
                      ROUND(AVG(p.hit_rate), 2) AS avg_hit_rate,
                      ROUND(AVG(p.ur), 2) AS avg_ur,
                      ROUND(MAX(CASE WHEN p.completed = 1 THEN p.pp END), 2) AS best_pp,
                      ROUND(MAX(CASE WHEN p.completed = 0 THEN p.pp END), 2) AS fail_pp,
                      SUM(p.miss) AS misses,
                      MAX(p.combo) AS best_combo,
                      b.artist, b.title, b.diff, b.mode, b.stars,
                      b.ranked_status
               FROM active_plays p
               LEFT JOIN beatmaps b ON b.md5 = p.md5
               WHERE p.day = ?
               GROUP BY p.md5
               ORDER BY plays DESC, last_played DESC""",
            (day,),
        ).fetchall()

    def day_maps_outside_sessions(self, day: str) -> List[sqlite3.Row]:
        """Карты за день, которые не попали ни в одну сессию."""
        return self.conn.execute(
            """SELECT p.md5,
                      COUNT(*) AS plays,
                      SUM(CASE WHEN p.completed = 0 THEN 1 ELSE 0 END) AS failed,
                      MAX(p.played_at) AS last_played,
                      COUNT(DISTINCT p.mods) AS mods_variants,
                      MIN(p.mods) AS mods_one,
                      GROUP_CONCAT(DISTINCT p.mods) AS mods_list,
                      ROUND(AVG(p.accuracy), 2) AS avg_accuracy,
                      ROUND(AVG(p.accuracy_od8), 2) AS avg_accuracy_od8,
                      ROUND(AVG(p.hit_rate), 2) AS avg_hit_rate,
                      ROUND(AVG(p.ur), 2) AS avg_ur,
                      ROUND(MAX(CASE WHEN p.completed = 1 THEN p.pp END), 2) AS best_pp,
                      ROUND(MAX(CASE WHEN p.completed = 0 THEN p.pp END), 2) AS fail_pp,
                      SUM(p.miss) AS misses,
                      MAX(p.combo) AS best_combo,
                      b.artist, b.title, b.diff, b.mode, b.stars,
                      b.ranked_status
               FROM active_plays p
               LEFT JOIN beatmaps b ON b.md5 = p.md5
               WHERE p.day = ?
                 AND NOT EXISTS (
                     SELECT 1 FROM sessions s
                     WHERE p.played_at >= s.started_at
                       AND p.played_at <= COALESCE(
                           s.ended_at, datetime('now', 'localtime')
                       )
                 )
               GROUP BY p.md5
               ORDER BY plays DESC, last_played DESC""",
            (day,),
        ).fetchall()

    @staticmethod
    def _mod_condition_sql(
        alias: str,
        mod_groups: Optional[List[List[int]]] = None,
        no_mods: bool = False,
    ) -> Tuple[str, List[int]]:
        if no_mods:
            return f"AND {alias}.mods = 0", []
        clauses: List[str] = []
        params: List[int] = []
        for group in mod_groups or []:
            bits = sorted({int(bit) for bit in group if int(bit)})
            if not bits:
                continue
            parts = []
            for bit in bits:
                parts.append(f"({alias}.mods & ?) != 0")
                params.append(bit)
            if len(parts) == 1:
                clauses.append(parts[0])
            else:
                clauses.append("(" + " OR ".join(parts) + ")")
        if not clauses:
            return "", []
        return "AND " + " AND ".join(clauses), params

    def all_maps(
        self,
        mod_groups: Optional[List[List[int]]] = None,
        no_mods: bool = False,
    ) -> List[sqlite3.Row]:
        cond, cond_params = self._mod_condition_sql(
            "p", mod_groups, no_mods
        )
        cursor = self.conn.execute(
            f"""WITH agg AS (
                    SELECT p.md5,
                           COUNT(*) AS plays,
                           COUNT(DISTINCT p.day) AS days,
                           MIN(p.day) AS first_played,
                           MAX(p.day) AS last_played,
                           ROUND(AVG(p.accuracy_od8), 2) AS avg_accuracy_od8,
                           ROUND(AVG(p.hit_rate), 2) AS avg_hit_rate,
                           ROUND(AVG(p.ur), 2) AS avg_ur,
                           ROUND(MAX(CASE WHEN p.completed = 1 THEN p.pp END), 2) AS best_pp,
                           ROUND(MAX(CASE WHEN p.completed = 0 THEN p.pp END), 2) AS fail_pp,
                           SUM(p.miss) AS misses,
                           GROUP_CONCAT(DISTINCT p.mods) AS mods_list,
                           MAX(CASE WHEN p.completed = 1 THEN
                               printf('%d|%014.4f|%012d|%s|%d',
                                   CASE WHEN p.pp IS NOT NULL THEN 1 ELSE 0 END,
                                   COALESCE(p.pp, 0.0),
                                   CASE WHEN p.score > 0 THEN p.score ELSE 0 END,
                                   COALESCE(printf('%.6f', p.accuracy), ''),
                                   COALESCE(p.mods, 0))
                           END) AS best_pack
                    FROM active_plays p
                    WHERE 1=1 {cond}
                    GROUP BY p.md5
                    HAVING SUM(CASE WHEN p.completed = 1 THEN 1 ELSE 0 END) > 0
                )
                SELECT a.md5,
                       a.plays,
                       a.days,
                       a.first_played,
                       a.last_played,
                       CASE
                           WHEN a.best_pack IS NULL
                                OR substr(a.best_pack, 31, instr(substr(a.best_pack, 31), '|') - 1) = ''
                           THEN NULL
                           ELSE ROUND(
                               CAST(
                                   substr(a.best_pack, 31, instr(substr(a.best_pack, 31), '|') - 1)
                                   AS REAL
                               ),
                               2
                           )
                       END AS best_accuracy,
                       a.avg_accuracy_od8,
                       a.avg_hit_rate,
                       a.avg_ur,
                       a.best_pp,
                       a.fail_pp,
                       a.misses,
                       a.mods_list,
                       CASE
                           WHEN a.best_pack IS NULL THEN NULL
                           ELSE CAST(
                               substr(a.best_pack, 31 + instr(substr(a.best_pack, 31), '|'))
                               AS INTEGER
                           )
                       END AS best_mods,
                       b.artist, b.artist_u, b.title, b.title_u, b.diff,
                       b.mode, b.stars, b.ranked_status,
                       b.folder, b.osu_file
                FROM agg a
                LEFT JOIN beatmaps b ON b.md5 = a.md5""",
            tuple(cond_params),
        )
        return cursor.fetchall()

    def top_maps(self, limit: int = 10) -> List[sqlite3.Row]:
        return self.conn.execute(
            """SELECT p.md5, COUNT(*) AS plays, COUNT(DISTINCT p.day) AS days,
                      ROUND(MAX(CASE WHEN p.completed = 1 THEN p.pp END), 2) AS best_pp,
                      ROUND(MAX(CASE WHEN p.completed = 0 THEN p.pp END), 2) AS fail_pp,
                      b.artist, b.title, b.diff, b.mode, b.stars,
                      b.ranked_status, b.beatmap_id, b.set_id
               FROM active_plays p
               LEFT JOIN beatmaps b ON b.md5 = p.md5
               GROUP BY p.md5
               HAVING SUM(CASE WHEN p.completed = 1 THEN 1 ELSE 0 END) > 0
               ORDER BY plays DESC, days DESC
               LIMIT ?""",
            (int(limit),),
        ).fetchall()

    def monthly_counts(self) -> Dict[str, int]:
        rows = self.conn.execute(
            """SELECT substr(day, 1, 7) AS ym, COUNT(*) AS plays
               FROM active_plays GROUP BY ym ORDER BY ym"""
        ).fetchall()
        return {row["ym"]: int(row["plays"]) for row in rows}

    def month_summary(self, month: str) -> Dict[str, object]:
        m_start = f"{month}-01"
        m_end = f"{month}-31"
        row = self.conn.execute(
            """SELECT COUNT(*) AS attempts,
                      COUNT(DISTINCT p.day) AS days,
                      COUNT(DISTINCT p.md5) AS maps,
                      SUM(CASE WHEN p.completed = 0 THEN 1 ELSE 0 END) AS failed,
                      ROUND(AVG(p.accuracy), 2) AS accuracy,
                      ROUND(AVG(p.accuracy_od8), 2) AS accuracy_od8,
                      ROUND(AVG(p.hit_rate), 2) AS hit_rate,
                      ROUND(AVG(p.ur), 2) AS ur,
                      ROUND(MAX(CASE WHEN p.completed = 1
                                      AND b.ranked_status IN (4, 5)
                                     THEN p.pp END), 2) AS best_pp
               FROM active_plays p
               LEFT JOIN beatmaps b ON b.md5 = p.md5
               WHERE p.day BETWEEN ? AND ?""",
            (m_start, m_end),
        ).fetchone()
        return dict(row) if row else {}

    def month_days(self, month: str) -> List[sqlite3.Row]:
        m_start = f"{month}-01"
        m_end = f"{month}-31"
        return self.conn.execute(
            """SELECT p.day, COUNT(*) AS plays,
                      COUNT(DISTINCT p.md5) AS maps,
                      SUM(CASE WHEN p.completed = 0 THEN 1 ELSE 0 END) AS failed,
                      ROUND(AVG(p.accuracy), 2) AS accuracy,
                      ROUND(AVG(p.accuracy_od8), 2) AS accuracy_od8,
                      ROUND(AVG(p.hit_rate), 2) AS hit_rate,
                      ROUND(AVG(p.ur), 2) AS ur,
                      ROUND(MAX(CASE WHEN p.completed = 1
                                      AND b.ranked_status IN (4, 5)
                                     THEN p.pp END), 2) AS best_pp,
                      SUM(p.miss) AS misses
               FROM active_plays p
               LEFT JOIN beatmaps b ON b.md5 = p.md5
               WHERE p.day BETWEEN ? AND ?
               GROUP BY p.day ORDER BY p.day""",
            (m_start, m_end),
        ).fetchall()

    def month_top_maps(self, month: str, limit: int = 10) -> List[sqlite3.Row]:
        m_start = f"{month}-01"
        m_end = f"{month}-31"
        return self.conn.execute(
            """SELECT p.md5, COUNT(*) AS plays,
                      ROUND(MAX(CASE WHEN p.completed = 1 THEN p.pp END), 2) AS best_pp,
                      ROUND(MAX(CASE WHEN p.completed = 0 THEN p.pp END), 2) AS fail_pp,
                      b.artist, b.title, b.diff, b.mode, b.stars,
                      b.ranked_status
               FROM active_plays p
               LEFT JOIN beatmaps b ON b.md5 = p.md5
               WHERE p.day BETWEEN ? AND ?
               GROUP BY p.md5
               HAVING SUM(CASE WHEN p.completed = 1 THEN 1 ELSE 0 END) > 0
               ORDER BY plays DESC, best_pp DESC
               LIMIT ?""",
            (m_start, m_end, int(limit)),
        ).fetchall()

    def map_summary(self, md5: str) -> Dict[str, object]:
        row = self.conn.execute(
            """SELECT p.md5,
                      COUNT(*) AS attempts,
                      SUM(CASE WHEN p.completed = 0 THEN 1 ELSE 0 END) AS failed,
                      COUNT(DISTINCT p.day) AS days,
                      MIN(p.day) AS first_played,
                      MAX(p.day) AS last_played,
                      ROUND(AVG(p.accuracy), 2) AS accuracy,
                      ROUND(AVG(p.accuracy_od8), 2) AS accuracy_od8,
                      ROUND(AVG(p.hit_rate), 2) AS hit_rate,
                      ROUND(AVG(p.ur), 2) AS ur,
                      ROUND(MAX(CASE WHEN p.completed = 1 THEN p.pp END), 2) AS best_pp,
                      ROUND(MAX(CASE WHEN p.completed = 0 THEN p.pp END), 2) AS fail_pp,
                      MAX(p.combo) AS best_combo,
                      SUM(p.miss) AS misses,
                      SUM(p.slider_breaks) AS slider_breaks,
                      b.artist, b.artist_u, b.title, b.title_u, b.diff,
                      b.mode, b.stars, b.od, b.ranked_status,
                      b.beatmap_id, b.set_id, b.folder, b.osu_file,
                      b.total_time_ms
               FROM active_plays p
               LEFT JOIN beatmaps b ON b.md5 = p.md5
               WHERE p.md5 = ?
               GROUP BY p.md5""",
            (md5,),
        ).fetchone()
        return dict(row) if row else {}

    def map_plays(self, md5: str) -> List[sqlite3.Row]:
        return self.conn.execute(
            """SELECT id, md5, played_at, day, score, mods, mode, c300, c100, c50,
                      geki, katu, miss, combo, accuracy, hit_rate, ur, pp,
                      completed, end_reason, source, slider_breaks, early_hits, late_hits,
                      accuracy_od8, skin, duration_ms, player, online_score_id,
                      ticks
               FROM active_plays WHERE md5 = ?
               ORDER BY played_at DESC, id DESC""",
            (md5,),
        ).fetchall()

    def day_metrics(self, day: str) -> Dict[str, object]:
        row = self.conn.execute(
            """SELECT COUNT(*) AS plays,
                      COUNT(DISTINCT p.md5) AS maps,
                      SUM(CASE WHEN p.completed = 0 THEN 1 ELSE 0 END) AS failed,
                      ROUND(AVG(p.accuracy), 2) AS accuracy,
                      ROUND(AVG(p.accuracy_od8), 2) AS accuracy_od8,
                      ROUND(AVG(p.hit_rate), 2) AS hit_rate,
                      ROUND(AVG(p.ur), 2) AS ur,
                      ROUND(AVG(CASE WHEN p.completed = 1
                                     THEN p.accuracy END), 2) AS completed_accuracy,
                      ROUND(AVG(CASE WHEN p.completed = 1
                                     THEN p.hit_rate END), 2) AS completed_hit_rate,
                      ROUND(AVG(CASE WHEN p.completed = 1
                                     THEN p.ur END), 2) AS completed_ur,
                      ROUND(MAX(CASE WHEN p.completed = 1
                                      AND b.ranked_status IN (4, 5)
                                     THEN p.pp END), 2) AS best_pp,
                      SUM(p.miss) AS misses,
                      (SELECT COUNT(*) FROM sessions s
                       WHERE s.day = p.day) AS sessions
               FROM active_plays p
               LEFT JOIN beatmaps b ON b.md5 = p.md5
               WHERE p.day=?""",
            (day,),
        ).fetchone()
        return dict(row) if row else {}

    @staticmethod
    def _quality_where(
        ranked_only: bool, filters: Optional[Dict[str, object]] = None
    ) -> Tuple[str, List[object]]:
        filters = filters or {}
        clauses: List[str] = []
        params: List[object] = []
        if ranked_only:
            clauses.append("b.ranked_status IN (4, 5)")
        mode = filters.get("mode")
        if mode is not None:
            clauses.append("p.mode = ?")
            params.append(int(mode))
        if filters.get("completed_only"):
            clauses.append("p.completed = 1")
        if filters.get("live_only"):
            clauses.append("p.source LIKE 'live%'")
        stars_min = filters.get("stars_min")
        if stars_min is not None:
            clauses.append("b.stars >= ?")
            params.append(float(stars_min))
        stars_max = filters.get("stars_max")
        if stars_max is not None:
            clauses.append("b.stars < ?")
            params.append(float(stars_max))
        mods = filters.get("mods") or []
        mod_bits = {name: bit for bit, name in MOD_BITS}
        if "NM" in mods:
            clauses.append("p.mods = 0")
        else:
            for name in mods:
                if name == "DT":
                    clauses.append(
                        "((p.mods & 64) != 0 OR (p.mods & 512) != 0)"
                    )
                    continue
                bit = mod_bits.get(str(name))
                if bit:
                    clauses.append("(p.mods & ?) != 0")
                    params.append(bit)
        return (
            " AND ".join(clauses) if clauses else "1=1",
            params,
        )

    def quality_days(
        self,
        limit: int = 30,
        ranked_only: bool = False,
        filters: Optional[Dict[str, object]] = None,
    ) -> List[sqlite3.Row]:
        where, params = self._quality_where(ranked_only, filters)
        return self.conn.execute(
            f"""SELECT p.day, COUNT(*) AS plays,
                       COUNT(DISTINCT p.md5) AS maps,
                       SUM(CASE WHEN p.completed = 0 THEN 1 ELSE 0 END) AS failed,
                       ROUND(AVG(p.hit_rate), 2) AS hit_rate,
                       ROUND(AVG(p.accuracy), 2) AS accuracy,
                       ROUND(AVG(p.accuracy_od8), 2) AS accuracy_od8,
                       ROUND(AVG(p.ur), 2) AS ur,
                       ROUND(MAX(CASE WHEN p.completed = 1
                                       AND b.ranked_status IN (4, 5)
                                      THEN p.pp END), 2) AS best_pp
                FROM active_plays p
                LEFT JOIN beatmaps b ON b.md5 = p.md5
                WHERE {where}
                GROUP BY p.day ORDER BY p.day DESC LIMIT ?""",
            (*params, int(limit)),
        ).fetchall()

    def quality_stats(
        self,
        limit: int = 30,
        ranked_only: bool = False,
        filters: Optional[Dict[str, object]] = None,
    ) -> Dict[str, object]:
        where, params = self._quality_where(ranked_only, filters)
        row = self.conn.execute(
            f"""WITH recent AS (
                    SELECT DISTINCT day FROM active_plays ORDER BY day DESC LIMIT ?
                )
                SELECT COUNT(*) AS plays,
                       SUM(CASE WHEN p.completed = 0 THEN 1 ELSE 0 END) AS failed,
                       ROUND(AVG(p.accuracy), 2) AS accuracy,
                       ROUND(AVG(p.accuracy_od8), 2) AS accuracy_od8,
                       ROUND(AVG(p.hit_rate), 2) AS hit_rate,
                       ROUND(AVG(p.ur), 2) AS ur,
                       ROUND(MAX(CASE WHEN p.completed = 1
                                       AND b.ranked_status IN (4, 5)
                                      THEN p.pp END), 2) AS best_pp,
                       COALESCE(SUM(p.miss), 0) AS misses,
                       COALESCE(SUM(p.slider_breaks), 0) AS slider_breaks,
                       COALESCE(SUM(p.early_hits), 0) AS early_hits,
                       COALESCE(SUM(p.late_hits), 0) AS late_hits
                FROM active_plays p
                LEFT JOIN beatmaps b ON b.md5 = p.md5
                WHERE p.day IN (SELECT day FROM recent)
                  AND {where}""",
            (int(limit), *params),
        ).fetchone()
        return dict(row) if row else {}

    def quality_days_range(
        self,
        start_day: str,
        end_day: str,
        ranked_only: bool = False,
        filters: Optional[Dict[str, object]] = None,
    ) -> List[sqlite3.Row]:
        where, params = self._quality_where(ranked_only, filters)
        return self.conn.execute(
            f"""SELECT p.day, COUNT(*) AS plays,
                       COUNT(DISTINCT p.md5) AS maps,
                       SUM(CASE WHEN p.completed = 0 THEN 1 ELSE 0 END) AS failed,
                       ROUND(AVG(p.hit_rate), 2) AS hit_rate,
                       ROUND(AVG(p.accuracy), 2) AS accuracy,
                       ROUND(AVG(p.accuracy_od8), 2) AS accuracy_od8,
                       ROUND(AVG(p.ur), 2) AS ur,
                       ROUND(MAX(CASE WHEN p.completed = 1
                                       AND b.ranked_status IN (4, 5)
                                      THEN p.pp END), 2) AS best_pp
                FROM active_plays p
                LEFT JOIN beatmaps b ON b.md5 = p.md5
                WHERE p.day BETWEEN ? AND ?
                  AND {where}
                GROUP BY p.day ORDER BY p.day DESC""",
            (str(start_day), str(end_day), *params),
        ).fetchall()

    def quality_stats_range(
        self,
        start_day: str,
        end_day: str,
        ranked_only: bool = False,
        filters: Optional[Dict[str, object]] = None,
    ) -> Dict[str, object]:
        where, params = self._quality_where(ranked_only, filters)
        row = self.conn.execute(
            f"""SELECT COUNT(*) AS plays,
                       SUM(CASE WHEN p.completed = 0 THEN 1 ELSE 0 END) AS failed,
                       ROUND(AVG(p.accuracy), 2) AS accuracy,
                       ROUND(AVG(p.accuracy_od8), 2) AS accuracy_od8,
                       ROUND(AVG(p.hit_rate), 2) AS hit_rate,
                       ROUND(AVG(p.ur), 2) AS ur,
                       ROUND(MAX(CASE WHEN p.completed = 1
                                       AND b.ranked_status IN (4, 5)
                                      THEN p.pp END), 2) AS best_pp,
                       COALESCE(SUM(p.miss), 0) AS misses,
                       COALESCE(SUM(p.slider_breaks), 0) AS slider_breaks,
                       COALESCE(SUM(p.early_hits), 0) AS early_hits,
                       COALESCE(SUM(p.late_hits), 0) AS late_hits
                FROM active_plays p
                LEFT JOIN beatmaps b ON b.md5 = p.md5
                WHERE p.day BETWEEN ? AND ?
                  AND {where}""",
            (str(start_day), str(end_day), *params),
        ).fetchone()
        return dict(row) if row else {}

    def today_highlights(self, day: Optional[str] = None) -> Dict[str, Optional[sqlite3.Row]]:
        target = day or date.today().isoformat()
        join = """FROM active_plays p LEFT JOIN beatmaps b ON b.md5 = p.md5
                  WHERE p.day = ? AND p.completed = 1"""
        best_accuracy = self.conn.execute(
            f"""SELECT p.*, b.artist, b.title, b.diff, b.mode
                {join} AND p.accuracy IS NOT NULL
                ORDER BY p.accuracy DESC LIMIT 1""",
            (target,),
        ).fetchone()
        best_ur = self.conn.execute(
            f"""SELECT p.*, b.artist, b.title, b.diff, b.mode
                {join} AND p.ur IS NOT NULL
                ORDER BY p.ur ASC LIMIT 1""",
            (target,),
        ).fetchone()
        best_combo = self.conn.execute(
            f"""SELECT p.*, b.artist, b.title, b.diff, b.mode
                {join} AND p.combo > 0
                ORDER BY p.combo DESC LIMIT 1""",
            (target,),
        ).fetchone()
        best_pp = self.conn.execute(
            f"""SELECT p.*, b.artist, b.title, b.diff, b.mode
                {join} AND p.pp IS NOT NULL
                  AND b.ranked_status IN (4, 5)
                ORDER BY p.pp DESC LIMIT 1""",
            (target,),
        ).fetchone()
        most_played = self.conn.execute(
            """SELECT p.md5, COUNT(*) AS plays, MAX(p.accuracy) AS accuracy,
                      b.artist, b.title, b.diff
               FROM active_plays p LEFT JOIN beatmaps b ON b.md5 = p.md5
               WHERE p.day = ?
               GROUP BY p.md5
               ORDER BY plays DESC, accuracy DESC LIMIT 1""",
            (target,),
        ).fetchone()
        return {
            "accuracy": best_accuracy,
            "ur": best_ur,
            "combo": best_combo,
            "pp": best_pp,
            "most_played": most_played,
        }

    def summary(self) -> Dict[str, object]:
        row = self.conn.execute(
            """SELECT COUNT(*) AS total,
                      COUNT(DISTINCT p.day) AS active_days,
                      COUNT(DISTINCT p.md5) AS unique_maps,
                      ROUND(AVG(p.accuracy), 2) AS avg_accuracy,
                      ROUND(AVG(p.accuracy_od8), 2) AS avg_accuracy_od8,
                      ROUND(AVG(p.hit_rate), 2) AS avg_hit_rate,
                      ROUND(AVG(p.ur), 2) AS avg_ur,
                      ROUND(MAX(CASE WHEN p.completed = 1
                                      AND b.ranked_status IN (4, 5)
                                     THEN p.pp END), 2) AS best_pp
               FROM active_plays p
               LEFT JOIN beatmaps b ON b.md5 = p.md5"""
        ).fetchone()
        total = int(row["total"])
        active_days = int(row["active_days"])
        unique_maps = int(row["unique_maps"])

        day_values = [
            r[0] for r in self.conn.execute("SELECT DISTINCT day FROM active_plays ORDER BY day")
        ]
        day_set = set(day_values)

        current = 0
        anchor = date.today()
        if anchor.isoformat() not in day_set:
            anchor -= timedelta(days=1)
        while anchor.isoformat() in day_set:
            current += 1
            anchor -= timedelta(days=1)

        best = 0
        run = 0
        previous: Optional[date] = None
        for value in day_values:
            d = date.fromisoformat(value)
            if previous is not None and (d - previous).days == 1:
                run += 1
            else:
                run = 1
            best = max(best, run)
            previous = d

        today_row = self.conn.execute(
            """SELECT COUNT(*) AS plays,
                      SUM(CASE WHEN completed = 0 THEN 1 ELSE 0 END) AS failed,
                      ROUND(AVG(accuracy), 2) AS accuracy,
                      ROUND(AVG(accuracy_od8), 2) AS accuracy_od8,
                      ROUND(AVG(hit_rate), 2) AS hit_rate,
                      ROUND(AVG(ur), 2) AS ur
               FROM active_plays WHERE day=?""",
            (date.today().isoformat(),),
        ).fetchone()

        return {
            "total": total,
            "active_days": active_days,
            "unique_maps": unique_maps,
            "current_streak": current,
            "best_streak": best,
            "avg_per_day": (total / active_days) if active_days else 0.0,
            "avg_accuracy": row["avg_accuracy"],
            "avg_accuracy_od8": row["avg_accuracy_od8"],
            "avg_hit_rate": row["avg_hit_rate"],
            "avg_ur": row["avg_ur"],
            "best_pp": row["best_pp"],
            "today": int(today_row["plays"] or 0) if today_row else 0,
            "today_failed": int(today_row["failed"] or 0) if today_row else 0,
            "today_accuracy": today_row["accuracy"] if today_row else None,
            "today_accuracy_od8": today_row["accuracy_od8"] if today_row else None,
            "today_hit_rate": today_row["hit_rate"] if today_row else None,
            "today_ur": today_row["ur"] if today_row else None,
        }

    def export_rows(self) -> List[sqlite3.Row]:
        return self.conn.execute(
            """SELECT p.played_at, p.day, p.score, p.mods, p.mode, p.md5,
                      p.c300, p.c100, p.c50, p.geki, p.katu, p.miss, p.combo,
                      p.accuracy, p.accuracy_od8, p.hit_rate, p.ur, p.pp,
                      p.completed, p.slider_breaks, p.early_hits, p.late_hits,
                      p.skin, p.player, p.online_score_id,
                      b.artist, b.title, b.diff
               FROM active_plays p
               LEFT JOIN beatmaps b ON b.md5 = p.md5
               ORDER BY p.played_at, p.score"""
        ).fetchall()


@dataclass(frozen=True)
class SyncResult:
    new_plays: int
    updated_plays: int
    total_plays: int
    beatmaps_updated: bool
    osu_dir: str
    meta_stamp: str


def is_osu_dir(path: os.PathLike) -> bool:
    p = Path(path)
    try:
        return p.is_dir() and ((p / "scores.db").is_file() or (p / "osu!.db").is_file())
    except OSError:
        return False


def detect_osu_dir() -> Optional[str]:
    candidates: List[Path] = []

    env_dir = os.environ.get("OSU_DIR")
    if env_dir:
        candidates.append(Path(env_dir))

    local = os.environ.get("LOCALAPPDATA")
    roaming = os.environ.get("APPDATA")
    if local:
        candidates.append(Path(local) / "osu!")
    if roaming:
        candidates.append(Path(roaming) / "osu!")
    try:
        candidates.append(Path.home() / "osu!")
    except RuntimeError:
        pass

    for letter in "CDEFGHIJKLMNOPQRSTUVWXYZ":
        candidates.append(Path(f"{letter}:\\osu!"))

    seen = set()
    for candidate in candidates:
        key = str(candidate).casefold()
        if key in seen:
            continue
        seen.add(key)
        if is_osu_dir(candidate):
            return str(candidate)
    return None


@dataclass
class Config:
    osu_dir: Optional[str] = None
    interval: int = 20
    backup_interval_hours: int = 24
    backup_keep: int = 3
    target_od: float = 8.0
    quality_days: int = 30
    quality_mode: str = "days"
    quality_reason_mode: str = "misses"
    chart_style_hit: str = "line"
    chart_style_acc: str = "line"
    chart_style_ur: str = "line"
    month_style_local: str = "bar"
    month_style_official: str = "bar"
    tab_order: str = "maps,days,summary,quality"
    dir_prompt_done: bool = False
    theme: str = "system"
    font_scale: int = 100
    language: str = "system"
    minimize_to_tray: bool = False
    days_sash: int = 365
    quality_ranked_only: bool = True
    cover_pos_x: int = 50
    cover_pos_y: int = 50
    profile_cover_pos_x: int = 50
    profile_cover_pos_y: int = 50
    background_image: str = ""
    background_mode: str = "cover"
    background_zoom: int = 100
    background_tint: bool = True
    player_filter: str = ""
    osu_user: str = ""
    custom_server_url: str = ""
    custom_server_user: str = ""
    accounts: List[Dict[str, str]] = field(default_factory=list)
    active_account: str = "osu"
    osutrack_enabled: bool = True
    osu_client_id: str = ""
    osu_client_secret: str = ""
    data: Dict[str, object] = None

    def __post_init__(self) -> None:
        if self.data is None:
            self.data = {}


def load_config(path: os.PathLike) -> Config:
    data: Dict[str, object] = {}
    try:
        with open(path, "r", encoding="utf-8-sig") as handle:
            loaded = json.load(handle)
        if isinstance(loaded, dict):
            data = loaded
    except (OSError, ValueError):
        pass

    osu_dir = data.get("osu_dir")
    if not isinstance(osu_dir, str) or not osu_dir.strip():
        osu_dir = None
    try:
        interval = max(5, min(600, int(data.get("interval", 20))))
    except (TypeError, ValueError):
        interval = 20
    try:
        backup_interval_hours = max(
            1, min(168, int(data.get("backup_interval_hours", 24)))
        )
    except (TypeError, ValueError):
        backup_interval_hours = 24
    try:
        backup_keep = max(1, min(50, int(data.get("backup_keep", 3))))
    except (TypeError, ValueError):
        backup_keep = 3
    try:
        target_od = max(0.0, min(10.0, float(data.get("target_od", 8.0))))
    except (TypeError, ValueError):
        target_od = 8.0
    try:
        quality_days = max(1, min(3650, int(data.get("quality_days", 30))))
    except (TypeError, ValueError):
        quality_days = 30
    quality_mode = (
        "month" if str(data.get("quality_mode", "days")) == "month"
        else "days"
    )
    quality_reason_mode = (
        "combo"
        if str(data.get("quality_reason_mode", "misses")) == "combo"
        else "misses"
    )

    def chart_style(key: str) -> str:
        value = str(data.get(key, "line"))
        return "bar" if value == "bar" else "line"

    def month_style(key: str, default: str = "bar") -> str:
        value = str(data.get(key, default))
        return value if value in ("bar", "line", "hidden") else default

    raw_enabled = data.get("osutrack_enabled", True)
    if isinstance(raw_enabled, str):
        osutrack_enabled = raw_enabled.strip().lower() not in (
            "", "0", "false", "no", "off"
        )
    else:
        osutrack_enabled = bool(raw_enabled)

    raw_dir_prompt_done = data.get("dir_prompt_done", False)
    if isinstance(raw_dir_prompt_done, str):
        dir_prompt_done = raw_dir_prompt_done.strip().lower() in (
            "1", "true", "yes", "on"
        )
    else:
        dir_prompt_done = bool(raw_dir_prompt_done)

    raw_minimize_to_tray = data.get("minimize_to_tray", False)
    if isinstance(raw_minimize_to_tray, str):
        minimize_to_tray = raw_minimize_to_tray.strip().lower() in (
            "1", "true", "yes", "on"
        )
    else:
        minimize_to_tray = bool(raw_minimize_to_tray)

    theme = str(data.get("theme") or "system").strip().lower()
    if (
        not theme
        or len(theme) > 40
        or not all(ch.isalnum() or ch in "_-" for ch in theme)
    ):
        theme = "system"
    if theme != "system" and not bool(data.get("theme_manual", False)):
        theme = "system"
    language = str(data.get("language") or "system").strip().lower() or "system"
    if language != "system" and not bool(data.get("language_manual", False)):
        language = "system"
    try:
        font_scale = max(80, min(160, int(float(data.get("font_scale", 100) or 100))))
    except (TypeError, ValueError):
        font_scale = 100
    try:
        cover_pos_x = max(0, min(100, int(data.get("cover_pos_x", 50))))
    except (TypeError, ValueError):
        cover_pos_x = 50
    try:
        cover_pos_y = max(0, min(100, int(data.get("cover_pos_y", 50))))
    except (TypeError, ValueError):
        cover_pos_y = 50
    try:
        background_zoom = max(
            100, min(300, int(data.get("background_zoom", 100) or 100))
        )
    except (TypeError, ValueError):
        background_zoom = 100
    background_tint = bool(data.get("background_tint", True))
    try:
        profile_cover_pos_x = max(
            0, min(100, int(data.get("profile_cover_pos_x", 50)))
        )
    except (TypeError, ValueError):
        profile_cover_pos_x = 50
    try:
        profile_cover_pos_y = max(
            0, min(100, int(data.get("profile_cover_pos_y", 50)))
        )
    except (TypeError, ValueError):
        profile_cover_pos_y = 50
    try:
        days_sash = max(220, min(2000, int(data.get("days_sash", 365))))
    except (TypeError, ValueError):
        days_sash = 365
    raw_quality_ranked = data.get("quality_ranked_only", True)
    if isinstance(raw_quality_ranked, str):
        quality_ranked_only = raw_quality_ranked.strip().lower() in (
            "1", "true", "yes", "on"
        )
    else:
        quality_ranked_only = bool(raw_quality_ranked)

    accounts: List[Dict[str, str]] = []
    seen_ids = set()
    raw_accounts = data.get("accounts")
    if isinstance(raw_accounts, list):
        for index, item in enumerate(raw_accounts):
            if not isinstance(item, dict):
                continue
            url = str(item.get("url") or "").strip()
            if not url:
                continue
            user = str(item.get("user") or "").strip()
            name = str(item.get("name") or "").strip()
            account_id = str(item.get("id") or "").strip()
            if (
                not account_id
                or account_id in seen_ids
                or account_id == "osu"
            ):
                account_id = f"acc{index + 1}"
                suffix = 2
                while account_id in seen_ids or account_id == "osu":
                    account_id = f"acc{index + 1}-{suffix}"
                    suffix += 1
            seen_ids.add(account_id)
            accounts.append({
                "id": account_id,
                "name": name,
                "url": url,
                "user": user,
            })
    active_account = str(data.get("active_account") or "").strip() or "osu"
    legacy_url = str(data.get("custom_server_url") or "").strip()
    legacy_user = str(data.get("custom_server_user") or "").strip()
    if not accounts and legacy_url:
        accounts = [{
            "id": "legacy",
            "name": "",
            "url": legacy_url,
            "user": legacy_user,
        }]
        active_account = "legacy"
    if active_account != "osu" and not any(
        account["id"] == active_account for account in accounts
    ):
        active_account = "osu"
    if active_account == "osu":
        custom_server_url = ""
        custom_server_user = ""
    else:
        active_entry = next(
            account for account in accounts
            if account["id"] == active_account
        )
        custom_server_url = active_entry["url"]
        custom_server_user = active_entry["user"]

    return Config(
        osu_dir=osu_dir,
        interval=interval,
        backup_interval_hours=backup_interval_hours,
        backup_keep=backup_keep,
        target_od=target_od,
        quality_days=quality_days,
        quality_mode=quality_mode,
        quality_reason_mode=quality_reason_mode,
        chart_style_hit=chart_style("chart_style_hit"),
        chart_style_acc=chart_style("chart_style_acc"),
        chart_style_ur=chart_style("chart_style_ur"),
        month_style_local=month_style("month_style_local", "bar"),
        month_style_official=month_style("month_style_official", "bar"),
        tab_order=str(
            data.get("tab_order") or "maps,days,summary,quality"
        ).strip(),
        dir_prompt_done=dir_prompt_done,
        theme=theme,
        font_scale=font_scale,
        language=language,
        minimize_to_tray=minimize_to_tray,
        days_sash=days_sash,
        quality_ranked_only=quality_ranked_only,
        cover_pos_x=cover_pos_x,
        cover_pos_y=cover_pos_y,
        profile_cover_pos_x=profile_cover_pos_x,
        profile_cover_pos_y=profile_cover_pos_y,
        background_image=str(
            data.get("background_image") or ""
        ).strip(),
        background_mode=str(
            data.get("background_mode") or "cover"
        ).strip().lower() or "cover",
        background_zoom=background_zoom,
        background_tint=background_tint,
        player_filter=str(data.get("player_filter") or "").strip(),
        osu_user=str(data.get("osu_user") or "").strip(),
        custom_server_url=custom_server_url,
        custom_server_user=custom_server_user,
        accounts=accounts,
        active_account=active_account,
        osutrack_enabled=osutrack_enabled,
        osu_client_id=str(data.get("osu_client_id") or "").strip(),
        osu_client_secret=str(data.get("osu_client_secret") or "").strip(),
        data=data,
    )


def save_config(path: os.PathLike, config: Config) -> None:
    config.data["osu_dir"] = config.osu_dir
    config.data["interval"] = config.interval
    config.data["backup_interval_hours"] = config.backup_interval_hours
    config.data["backup_keep"] = config.backup_keep
    config.data["target_od"] = config.target_od
    config.data["quality_days"] = config.quality_days
    config.data["quality_mode"] = config.quality_mode
    config.data["quality_reason_mode"] = config.quality_reason_mode
    config.data["chart_style_hit"] = config.chart_style_hit
    config.data["chart_style_acc"] = config.chart_style_acc
    config.data["chart_style_ur"] = config.chart_style_ur
    config.data["month_style_local"] = config.month_style_local
    config.data["month_style_official"] = config.month_style_official
    config.data["tab_order"] = config.tab_order
    config.data["dir_prompt_done"] = config.dir_prompt_done
    config.data["theme"] = config.theme
    config.data["theme_manual"] = config.theme != "system"
    config.data["font_scale"] = config.font_scale
    config.data["language"] = config.language
    config.data["language_manual"] = config.language != "system"
    config.data["minimize_to_tray"] = config.minimize_to_tray
    config.data["days_sash"] = config.days_sash
    config.data["quality_ranked_only"] = config.quality_ranked_only
    config.data["cover_pos_x"] = config.cover_pos_x
    config.data["cover_pos_y"] = config.cover_pos_y
    config.data["profile_cover_pos_x"] = config.profile_cover_pos_x
    config.data["profile_cover_pos_y"] = config.profile_cover_pos_y
    config.data["background_image"] = config.background_image
    config.data["background_mode"] = config.background_mode
    config.data["background_zoom"] = config.background_zoom
    config.data["background_tint"] = bool(config.background_tint)
    config.data["player_filter"] = config.player_filter
    config.data["osu_user"] = config.osu_user
    clean_accounts: List[Dict[str, str]] = []
    used_ids = set()
    for index, item in enumerate(config.accounts or []):
        if not isinstance(item, dict):
            continue
        url = str(item.get("url") or "").strip()
        if not url:
            continue
        account_id = str(item.get("id") or "").strip()
        if (
            not account_id
            or account_id in used_ids
            or account_id == "osu"
        ):
            account_id = f"acc{index + 1}"
            suffix = 2
            while account_id in used_ids or account_id == "osu":
                account_id = f"acc{index + 1}-{suffix}"
                suffix += 1
        used_ids.add(account_id)
        clean_accounts.append({
            "id": account_id,
            "name": str(item.get("name") or "").strip(),
            "url": url,
            "user": str(item.get("user") or "").strip(),
        })
    config.accounts = clean_accounts
    active_entry = next(
        (
            account for account in clean_accounts
            if account["id"] == config.active_account
        ),
        None,
    )
    if active_entry is None:
        config.active_account = "osu"
        config.custom_server_url = ""
        config.custom_server_user = ""
    else:
        config.custom_server_url = active_entry["url"]
        config.custom_server_user = active_entry["user"]
    config.data["accounts"] = clean_accounts
    config.data["active_account"] = config.active_account
    config.data["custom_server_url"] = config.custom_server_url
    config.data["custom_server_user"] = config.custom_server_user
    config.data["osutrack_enabled"] = config.osutrack_enabled
    if config.osu_client_id:
        config.data["osu_client_id"] = config.osu_client_id
    else:
        config.data.pop("osu_client_id", None)
    if config.osu_client_secret:
        config.data["osu_client_secret"] = config.osu_client_secret
    else:
        config.data.pop("osu_client_secret", None)
    target = Path(path)
    target.parent.mkdir(parents=True, exist_ok=True)
    temp = target.with_suffix(target.suffix + ".tmp")
    with open(temp, "w", encoding="utf-8") as handle:
        json.dump(config.data, handle, ensure_ascii=False, indent=2)
    os.replace(temp, target)


def sync_once(
    db: PlayDB,
    osu_dir: os.PathLike,
    status_cb: Optional[Callable[[str], None]] = None,
    force: bool = False,
) -> SyncResult:
    """
    Догоняет базу до текущего состояния scores.db/osu!.db.
    Возвращает число реально добавленных записей.
    """
    root = Path(osu_dir)
    scores_path = root / "scores.db"
    osu_db_path = root / "osu!.db"

    if not root.is_dir():
        raise SyncError(f"Папка osu! не найдена: {root}")
    if not scores_path.is_file():
        raise SyncError("В папке osu! нет scores.db — результатов пока нет")

    beatmaps_updated = False
    if osu_db_path.is_file():
        try:
            stat = osu_db_path.stat()
            stamp = f"{stat.st_mtime_ns}:{stat.st_size}"
        except OSError:
            stamp = ""

        good_stamp = db.get_meta("osu_db_stamp")
        bad_stamp = db.get_meta("osu_db_stamp_failed")
        metadata_version_ok = db.get_meta("metadata_schema") == METADATA_SCHEMA_VERSION
        if stamp and stamp != bad_stamp and (stamp != good_stamp or not metadata_version_ok):
            if status_cb:
                status_cb("Обновляю названия карт…")
            try:
                beatmaps = parse_osu_db(osu_db_path)
                db.upsert_beatmaps(beatmaps.values())
                db.set_meta("osu_db_stamp", stamp)
                db.set_meta("osu_db_stamp_failed", "")
                db.set_meta("metadata_schema", METADATA_SCHEMA_VERSION)
                beatmaps_updated = True
            except ParseError:
                db.set_meta("osu_db_stamp_failed", stamp)
                if status_cb:
                    status_cb("Названия карт прочитать не удалось")

    try:
        scores_stat = scores_path.stat()
        scores_stamp = f"{scores_stat.st_mtime_ns}:{scores_stat.st_size}"
    except OSError:
        scores_stamp = ""

    last_scores_stamp = db.get_meta("scores_db_stamp")
    if not force and not beatmaps_updated and scores_stamp and scores_stamp == last_scores_stamp:
        new_plays, updated_plays = 0, 0
    else:
        plays = parse_scores_db(scores_path)
        new_plays, updated_plays = db.insert_plays(plays)
        if scores_stamp:
            db.set_meta("scores_db_stamp", scores_stamp)
        try:
            db.backfill_od8()
        except Exception:
            pass
    return SyncResult(
        new_plays=new_plays,
        updated_plays=updated_plays,
        total_plays=db.total_plays(),
        beatmaps_updated=beatmaps_updated,
        osu_dir=str(root),
        meta_stamp=db.get_meta("osu_db_stamp"),
    )


_LOG_LOCK = threading.Lock()


def append_log(path: os.PathLike, message: str) -> None:
    """Потокобезопасный лог с ротацией в .1.log при превышении 1.5 МБ."""
    try:
        target = Path(path)
        with _LOG_LOCK:
            target.parent.mkdir(parents=True, exist_ok=True)
            if target.exists() and target.stat().st_size > 1_500_000:
                rotated = target.with_name(f"{target.stem}.1{target.suffix}")
                try:
                    os.replace(target, rotated)
                except OSError:
                    target.write_text("", encoding="utf-8")
            stamp = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
            with open(target, "a", encoding="utf-8") as handle:
                handle.write(f"[{stamp}] {message}\n")
    except OSError:
        pass


def install_exception_logging(path: os.PathLike) -> None:
    """Перехватывает необработанные исключения в потоках и главном потоке."""
    log_target = Path(path)

    def _sys_hook(exc_type, exc_value, exc_tb) -> None:
        if issubclass(exc_type, KeyboardInterrupt):
            sys.__excepthook__(exc_type, exc_value, exc_tb)
            return
        tb = "".join(traceback.format_exception(exc_type, exc_value, exc_tb)).rstrip()
        append_log(log_target, f"CRASH (main):\n{tb}")
        sys.__excepthook__(exc_type, exc_value, exc_tb)

    sys.excepthook = _sys_hook

    if hasattr(threading, "excepthook"):
        orig_thread_hook = threading.excepthook

        def _thread_hook(args) -> None:
            if issubclass(args.exc_type, SystemExit):
                return
            name = getattr(args.thread, "name", "thread")
            tb = "".join(
                traceback.format_exception(args.exc_type, args.exc_value, args.exc_traceback)
            ).rstrip()
            append_log(log_target, f"CRASH ({name}):\n{tb}")
            if orig_thread_hook is not None:
                orig_thread_hook(args)

        threading.excepthook = _thread_hook
