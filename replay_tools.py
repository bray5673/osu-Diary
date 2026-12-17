"""Поиск локальных реплеев osu! (.osr) и ссылки на реплеи с сайта."""

from __future__ import annotations

import lzma
import os
import re
import struct
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Tuple

from playlog_core import Reader


CACHE: Dict[str, Tuple[Tuple[int, int], List["ReplayInfo"]]] = {}


@dataclass(frozen=True)
class ReplayInfo:
    path: Path
    md5: str
    player: str
    score: int
    mods: int
    mode: int
    ticks: int
    c300: int = 0
    c100: int = 0
    c50: int = 0
    geki: int = 0
    katu: int = 0
    miss: int = 0
    combo: int = 0
    perfect: bool = False
    artist: str = ""
    title: str = ""
    diff: str = ""
    beatmap_id: int = 0
    duration_ms: int = 0
    completed: bool = True
    end_reason: str = "completed"
    judged_objects: int = 0
    object_count: int = 0
    last_life: float = -1.0
    life_samples: int = 0


_NAME_SUFFIX = re.compile(
    r"\s*\(\d{4}-\d{2}-\d{2}\)\s*osu(?:-\d+)?\s*$", re.IGNORECASE
)
_DOWNLOADED_NAME = re.compile(r"^replay-osu_(\d+)_(\d+)$", re.IGNORECASE)


def beatmap_meta_from_filename(
    path: Path, player: str = ""
) -> Tuple[str, str, str, int]:
    """Достаёт artist/title/diff из имени .osr, если карты нет в osu!.db."""
    stem = Path(path).stem.strip()
    downloaded = _DOWNLOADED_NAME.match(stem)
    if downloaded:
        return "", "", "", int(downloaded.group(1))
    stem = _NAME_SUFFIX.sub("", stem).strip()
    player = str(player or "").strip()
    if player:
        prefix = f"{player} - "
        if stem.casefold().startswith(prefix.casefold()):
            stem = stem[len(prefix):].strip()
    diff = ""
    if stem.endswith("]"):
        start = stem.rfind("[")
        if start > 0:
            diff = stem[start + 1:-1].strip()
            stem = stem[:start].strip()
    artist = ""
    title = stem
    if " - " in stem:
        artist, title = stem.split(" - ", 1)
    return artist.strip(), title.strip(), diff, 0


def parse_life_bar(value: str) -> Tuple[int, float, int]:
    """Возвращает (последнее время в мс, последняя жизнь, число точек)."""
    last_time = 0
    last_life = -1.0
    samples = 0
    for part in str(value or "").split(","):
        part = part.strip()
        if not part or "|" not in part:
            continue
        time_text, life_text = part.split("|", 1)
        try:
            time_ms = int(time_text)
            life = float(life_text)
        except ValueError:
            continue
        if time_ms < 0:
            continue
        last_time = max(last_time, time_ms)
        last_life = life
        samples += 1
    return last_time, last_life, samples


def read_replay_duration(path: Path) -> int:
    """Длительность реплея по последнему кадру, если нет life bar."""
    try:
        data = Path(path).read_bytes()
        reader = Reader(data)
        reader.u8()
        reader.i32()
        reader.string()
        reader.string()
        reader.string()
        for _ in range(6):
            reader.u16()
        reader.i32()
        reader.u16()
        reader.boolean()
        reader.i32()
        reader.string()
        reader.i64()
        replay_length = reader.i32()
        if replay_length <= 0:
            return 0
        raw = data[reader.pos:reader.pos + replay_length]
        text = lzma.decompress(raw).decode("utf-8", "replace")
        total = 0
        for frame in text.split(","):
            if not frame:
                continue
            try:
                delta = int(frame.split("|", 1)[0])
            except ValueError:
                continue
            if delta > 0:
                total += delta
        return total
    except Exception:
        return 0


def read_object_count(path: Path) -> int:
    """Количество hit objects в .osu (круги + слайдеры + спиннеры)."""
    try:
        count = 0
        in_objects = False
        with open(path, "r", encoding="utf-8-sig", errors="replace") as handle:
            for line in handle:
                stripped = line.strip()
                if stripped.startswith("["):
                    in_objects = stripped == "[HitObjects]"
                    continue
                if in_objects and stripped:
                    count += 1
        return count
    except OSError:
        return 0


def read_osr_header(path: Path) -> Optional[ReplayInfo]:
    """Читает только заголовок .osr, без самого реплея."""
    try:
        with open(path, "rb") as handle:
            data = handle.read(8 * 1024)
        reader = Reader(data)
        mode = reader.u8()
        reader.i32()
        md5 = reader.string().strip().lower()
        player = reader.string()
        reader.string()
        c300 = reader.u16()
        c100 = reader.u16()
        c50 = reader.u16()
        geki = reader.u16()
        katu = reader.u16()
        miss = reader.u16()
        score = reader.i32()
        combo = reader.u16()
        perfect = reader.boolean()
        mods = reader.i32()
        life_bar = reader.string()
        ticks = reader.i64()
        reader.i32()
        if not md5:
            return None
        duration_ms, last_life, life_samples = parse_life_bar(life_bar)
        judged = int(c300 + c100 + c50 + miss)
        failed_by_life = life_samples >= 2 and last_life <= 0.001
        artist, title, diff, beatmap_id = beatmap_meta_from_filename(path, player)
        return ReplayInfo(
            path=path,
            md5=md5,
            player=player,
            score=int(score),
            mods=int(mods),
            mode=int(mode),
            ticks=int(ticks),
            c300=int(c300),
            c100=int(c100),
            c50=int(c50),
            geki=int(geki),
            katu=int(katu),
            miss=int(miss),
            combo=int(combo),
            perfect=bool(perfect),
            artist=artist,
            title=title,
            diff=diff,
            beatmap_id=beatmap_id,
            duration_ms=duration_ms,
            completed=not failed_by_life,
            end_reason="fail" if failed_by_life else "completed",
            judged_objects=judged,
            last_life=last_life,
            life_samples=life_samples,
        )
    except Exception:
        return None


def scan_replays(replays_dir: Path) -> List[ReplayInfo]:
    try:
        path_key = str(replays_dir.resolve())
        entries: List[Tuple[str, int, Path]] = []
        max_mtime = 0
        with os.scandir(replays_dir) as it:
            for entry in it:
                if not entry.name.lower().endswith(".osr") or not entry.is_file():
                    continue
                mtime = entry.stat().st_mtime_ns
                if mtime > max_mtime:
                    max_mtime = mtime
                entries.append((entry.name, mtime, Path(entry.path)))
        stamp = (len(entries), max_mtime)
        cached = CACHE.get(path_key)
        if cached is not None and cached[0] == stamp:
            return cached[1]
        entries.sort(key=lambda item: item[0])
    except OSError:
        return []

    infos: List[ReplayInfo] = []
    for _name, _mtime, item in entries:
        info = read_osr_header(item)
        if info is not None:
            infos.append(info)
    CACHE[path_key] = (stamp, infos)
    return infos


def find_local_replay(
    replays_dir: Optional[Path],
    md5: str,
    score: int = 0,
    player: str = "",
    ticks: int = 0,
    name_prefix: str = "",
    exact_only: bool = False,
) -> Optional[ReplayInfo]:
    if replays_dir is None or not replays_dir.is_dir():
        return None
    md5 = str(md5 or "").strip().lower()
    if not md5:
        return None
    if name_prefix:
        try:
            files = sorted(replays_dir.glob(f"{name_prefix}*.osr"))
        except OSError:
            return None
        infos = [
            info for info in (read_osr_header(item) for item in files)
            if info is not None and info.md5 == md5
        ]
    else:
        infos = [item for item in scan_replays(replays_dir) if item.md5 == md5]
    if not infos:
        return None

    player_key = str(player or "").strip().casefold()
    if player_key:
        own = [
            item for item in infos
            if item.player.strip().casefold() == player_key
        ]
        if not own:
            return None
        infos = own

    exact = [item for item in infos if score and int(item.score) == int(score)]
    if not exact and ticks:
        exact = [
            item for item in infos
            if abs(item.ticks - int(ticks)) <= 100_000_000
        ]
    if exact:
        infos = exact
    elif exact_only:
        return None

    def rank(info: ReplayInfo) -> tuple:
        same_player = bool(player_key) and info.player.strip().casefold() == player_key
        tick_delta = abs(info.ticks - int(ticks)) if ticks else 10 ** 18
        score_delta = abs(int(info.score) - int(score)) if score else 10 ** 18
        return (
            0 if same_player else 1,
            tick_delta,
            score_delta,
        )

    return min(infos, key=rank)


RULESETS = ("osu", "taiko", "fruits", "mania")


def _ruleset(mode: int) -> str:
    try:
        return RULESETS[int(mode)]
    except (IndexError, ValueError):
        return "osu"


def replay_page_url(score_id: int, mode: int = 0) -> str:
    return f"https://osu.ppy.sh/scores/{_ruleset(mode)}/{int(score_id)}"


def replay_download_url(score_id: int, mode: int = 0) -> str:
    return f"https://osu.ppy.sh/scores/{_ruleset(mode)}/{int(score_id)}/download"


def _write_uleb(buffer: bytearray, value: int) -> None:
    while True:
        byte = value & 0x7F
        value >>= 7
        if value:
            buffer.append(byte | 0x80)
        else:
            buffer.append(byte)
            return


def _write_string(buffer: bytearray, text: str) -> None:
    data = str(text or "").encode("utf-8")
    if not data:
        buffer.append(0)
        return
    buffer.append(0x0B)
    _write_uleb(buffer, len(data))
    buffer.extend(data)


def find_embedded_replay(
    scores_path: Path,
    md5: str,
    score: int = 0,
    ticks: int = 0,
    player: str = "",
) -> Optional[Dict[str, object]]:
    """Ищет реплей внутри scores.db (он есть в игре, но не сохранён в .osr)."""
    md5_key = str(md5 or "").strip().lower()
    if not md5_key:
        return None
    try:
        data = Path(scores_path).read_bytes()
    except OSError:
        return None
    reader = Reader(data)
    player_key = str(player or "").strip().casefold()
    best = None
    best_rank = None
    try:
        reader.i32()
        beatmap_count = reader.i32()
        if not (0 <= beatmap_count <= 1_000_000):
            return None
        for _ in range(beatmap_count):
            container_md5 = reader.string().strip().lower()
            score_count = reader.i32()
            if not (0 <= score_count <= 1_000_000):
                return None
            if container_md5 and container_md5 != md5_key:
                for _ in range(score_count):
                    reader.skip(5)
                    reader.skip_string()
                    reader.skip_string()
                    reader.skip_string()
                    reader.skip(23)
                    reader.skip_string()
                    reader.skip(8)
                    rlen = reader.i32()
                    if rlen > 0:
                        reader.skip(rlen)
                    reader.skip(8)
                continue
            for _ in range(score_count):
                mode = reader.u8()
                score_version = reader.i32()
                beatmap_md5 = (
                    reader.string().strip().lower() or container_md5
                )
                player_name = reader.string()
                replay_md5 = reader.string()
                c300 = reader.u16()
                c100 = reader.u16()
                c50 = reader.u16()
                geki = reader.u16()
                katu = reader.u16()
                miss = reader.u16()
                score_value = reader.i32()
                combo = reader.u16()
                perfect = reader.boolean()
                mods = reader.i32()
                hp = reader.string()
                ticks_value = reader.i64()
                replay_length = reader.i32()
                replay_start = reader.pos
                if replay_length > 0:
                    reader.skip(replay_length)
                online_score_id = reader.i64()
                if (
                    beatmap_md5 != md5_key
                    or replay_length <= 0
                ):
                    continue
                replay_data = data[replay_start:replay_start + replay_length]
                if not replay_data:
                    continue
                if player_key and player_name.strip().casefold() != player_key:
                    continue
                rank = (
                    0 if score and int(score_value) == int(score) else 1,
                    abs(int(ticks_value) - int(ticks)) if ticks else 0,
                    abs(int(score_value) - int(score)) if score else 0,
                )
                if best_rank is None or rank < best_rank:
                    best_rank = rank
                    best = {
                        "mode": mode,
                        "score_version": score_version,
                        "md5": beatmap_md5,
                        "player": player_name,
                        "replay_md5": replay_md5,
                        "c300": c300,
                        "c100": c100,
                        "c50": c50,
                        "geki": geki,
                        "katu": katu,
                        "miss": miss,
                        "score": score_value,
                        "combo": combo,
                        "perfect": perfect,
                        "mods": mods,
                        "hp": hp,
                        "ticks": ticks_value,
                        "replay_data": replay_data,
                        "online_score_id": online_score_id,
                    }
    except (OSError, IndexError, struct.error):
        return None
    return best


def write_embedded_replay(
    info: Dict[str, object], output_path: Path
) -> bool:
    """Собирает .osr из данных scores.db."""
    replay_data = info.get("replay_data")
    if not isinstance(replay_data, (bytes, bytearray)) or not replay_data:
        return False
    try:
        buffer = bytearray()
        buffer.append(int(info.get("mode") or 0) & 0xFF)
        buffer.extend(struct.pack("<i", int(info.get("score_version") or 0)))
        _write_string(buffer, str(info.get("md5") or ""))
        _write_string(buffer, str(info.get("player") or ""))
        _write_string(buffer, str(info.get("replay_md5") or ""))
        for key in ("c300", "c100", "c50", "geki", "katu", "miss"):
            buffer.extend(struct.pack("<H", max(0, int(info.get(key) or 0)) & 0xFFFF))
        buffer.extend(struct.pack("<i", int(info.get("score") or 0)))
        buffer.extend(struct.pack("<H", max(0, int(info.get("combo") or 0)) & 0xFFFF))
        buffer.append(1 if info.get("perfect") else 0)
        buffer.extend(struct.pack("<i", int(info.get("mods") or 0)))
        _write_string(buffer, str(info.get("hp") or ""))
        buffer.extend(struct.pack("<q", int(info.get("ticks") or 0)))
        buffer.extend(struct.pack("<i", len(replay_data)))
        buffer.extend(replay_data)
        buffer.extend(struct.pack("<q", int(info.get("online_score_id") or 0)))
        output_path = Path(output_path)
        output_path.parent.mkdir(parents=True, exist_ok=True)
        output_path.write_bytes(buffer)
        return True
    except (OSError, struct.error, TypeError, ValueError):
        return False


def open_replay(path: Path, osu_exe: Optional[Path] = None) -> bool:
    """Открывает .osr как двойной клик — обычно это запускает osu!."""
    try:
        if os.name == "nt":
            os.startfile(str(path))
            return True
        opener = "open" if sys.platform == "darwin" else "xdg-open"
        subprocess.Popen([opener, str(path)])
        return True
    except OSError:
        if os.name == "nt" and osu_exe is not None and osu_exe.is_file():
            try:
                subprocess.Popen([str(osu_exe), str(path)])
                return True
            except OSError:
                return False
        return False
