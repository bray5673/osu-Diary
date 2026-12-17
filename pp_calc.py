"""Расчёт PP через rosu-pp-py (официальная формула osu!)."""

from __future__ import annotations

from collections import OrderedDict
import threading
from pathlib import Path
from typing import Callable, Dict, Optional, Tuple

try:
    from rosu_pp_py import Beatmap, Difficulty, Performance
    AVAILABLE = True
    IMPORT_ERROR = ""
except Exception as exc:
    AVAILABLE = False
    IMPORT_ERROR = str(exc)


PP_DISABLED_MODS = (1 << 7) | (1 << 13)


def pp_mods_disabled(mods: int) -> bool:
    return bool(int(mods) & PP_DISABLED_MODS)


class PPCalculator:
    """Считает PP для записей scores.db. Кэширует сложность карт по (md5, mods)."""

    def __init__(self, songs_dir: Path, max_beatmaps: int = 256):
        self.songs_dir = Path(songs_dir)
        self._max_beatmaps = max(16, int(max_beatmaps))
        self._beatmaps: "OrderedDict[str, object]" = OrderedDict()
        self._attrs: Dict[Tuple[str, int], object] = {}
        self._lock = threading.Lock()

    def map_path(self, folder: str, osu_file: str) -> Optional[Path]:
        if not folder or not osu_file:
            return None
        path = self.songs_dir / folder / osu_file
        return path if path.is_file() else None

    def _get_beatmap(self, md5: str, path: Path):
        key = str(path)
        beatmap = self._beatmaps.get(key)
        if beatmap is not None:
            self._beatmaps.move_to_end(key)
            return beatmap
        beatmap = Beatmap(path=key)
        self._beatmaps[key] = beatmap
        if len(self._beatmaps) > self._max_beatmaps:
            self._beatmaps.popitem(last=False)
        return beatmap

    def _map_data(
        self, md5: str, folder: str, osu_file: str, mods: int
    ) -> Optional[Tuple[object, object, int, int]]:
        if not AVAILABLE:
            return None
        path = self.map_path(folder, osu_file)
        if path is None:
            return None
        try:
            with self._lock:
                beatmap = self._get_beatmap(md5, path)
                attrs = self._attrs.get((md5, int(mods)))
                if attrs is None:
                    attrs = Difficulty(mods=int(mods)).calculate(beatmap)
                    self._attrs[(md5, int(mods))] = attrs
                return beatmap, attrs, int(beatmap.n_objects), int(attrs.max_combo)
        except Exception:
            return None

    def map_info(
        self, md5: str, folder: str, osu_file: str, mods: int
    ) -> Optional[Tuple[int, int, float]]:
        data = self._map_data(md5, folder, osu_file, mods)
        if data is None:
            return None
        _beatmap, attrs, objects, max_combo = data
        return objects, max_combo, round(float(attrs.stars), 2)

    def pp_for_map(
        self,
        md5: str,
        folder: str,
        osu_file: str,
        mods: int,
        accuracy: float = 100.0,
        combo: int = 0,
    ) -> Optional[Tuple[float, float]]:
        """PP и звёзды для карты при заданных модах и аккураси."""
        if pp_mods_disabled(mods):
            return None
        data = self._map_data(md5, folder, osu_file, mods)
        if data is None:
            return None
        _beatmap, attrs, _objects, _max_combo = data
        try:
            perf = Performance(
                mods=int(mods),
                lazer=False,
                accuracy=max(0.0, min(100.0, float(accuracy))),
                combo=int(combo),
            )
            result = perf.calculate(attrs)
            return round(float(result.pp), 2), round(float(result.difficulty.stars), 2)
        except Exception:
            return None

    def pp_for_counts(
        self,
        md5: str,
        folder: str,
        osu_file: str,
        mods: int,
        n300: int,
        n100: int,
        n50: int,
        misses: int,
        combo: int = 0,
    ) -> Optional[Tuple[float, float, float]]:
        """PP, звёзды и аккураси по конкретным 300/100/50/миссам."""
        if pp_mods_disabled(mods):
            return None
        data = self._map_data(md5, folder, osu_file, mods)
        if data is None:
            return None
        _beatmap, attrs, _objects, _max_combo = data
        try:
            perf = Performance(
                mods=int(mods),
                lazer=False,
                combo=max(0, int(combo)),
                n300=max(0, int(n300)),
                n100=max(0, int(n100)),
                n50=max(0, int(n50)),
                misses=max(0, int(misses)),
            )
            result = perf.calculate(attrs)
            total = n300 + n100 + n50 + misses
            accuracy = (
                (300.0 * n300 + 100.0 * n100 + 50.0 * n50)
                / (300.0 * total) * 100.0
                if total else 0.0
            )
            return (
                round(float(result.pp), 2),
                round(float(result.difficulty.stars), 2),
                round(accuracy, 2),
            )
        except Exception:
            return None

    def pp_for_row(self, row) -> Optional[float]:
        if not AVAILABLE:
            return None
        try:
            source = str(row["source"] or "")
            completed = int(row["completed"] if row["completed"] is not None else 1)
            if source.startswith("replay") and completed == 0:
                return None
        except (KeyError, IndexError, TypeError, ValueError):
            pass
        mods = int(row["mods"] or 0)
        if pp_mods_disabled(mods):
            return None
        if int(row["score"] or 0) <= 0:
            return None
        folder = str(row["folder"] or "")
        osu_file = str(row["osu_file"] or "")
        path = self.map_path(folder, osu_file)
        if path is None:
            return None

        md5 = str(row["md5"])
        try:
            with self._lock:
                beatmap = self._get_beatmap(md5, path)
                attrs = self._attrs.get((md5, mods))
                if attrs is None:
                    attrs = Difficulty(mods=mods).calculate(beatmap)
                    self._attrs[(md5, mods)] = attrs
                perf = Performance(
                    mods=mods,
                    lazer=False,
                    combo=int(row["combo"] or 0),
                    n300=int(row["c300"] or 0),
                    n100=int(row["c100"] or 0),
                    n50=int(row["c50"] or 0),
                    misses=int(row["miss"] or 0),
                )
                result = perf.calculate(attrs)
            pp = float(result.pp)
            if pp <= 0 or pp > 100_000:
                return None
            return round(pp, 2)
        except Exception:
            return None


def backfill_pp(
    db,
    calculator: PPCalculator,
    batch_size: int = 200,
    progress: Optional[Callable[[int], None]] = None,
    stop_event: Optional[threading.Event] = None,
) -> int:
    """Считает PP для всех ещё не посчитанных попыток. Возвращает число."""
    done = 0
    commit_chunk = 50
    has_batch = hasattr(db, "set_pp_batch")
    while not (stop_event and stop_event.is_set()):
        rows = db.pending_pp(batch_size)
        if not rows:
            break
        pending_updates = []
        for row in rows:
            if stop_event and stop_event.is_set():
                if pending_updates and has_batch:
                    db.set_pp_batch(pending_updates)
                return done
            pp = calculator.pp_for_row(row)
            if has_batch:
                pending_updates.append((pp, int(row["id"])))
                if len(pending_updates) >= commit_chunk:
                    db.set_pp_batch(pending_updates)
                    pending_updates.clear()
            else:
                db.set_pp(int(row["id"]), pp)
            done += 1
        if pending_updates and has_batch:
            db.set_pp_batch(pending_updates)
        if progress:
            progress(done)
    return done
