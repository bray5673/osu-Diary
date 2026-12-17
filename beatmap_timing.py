"""Приблизительный темп карты osu!: BPM, деление и пик нот в секунду.

BPM берётся из красных (uninherited) тайминг-поинтов:
    BPM = 60000 / beatLength

Деление (1/1 … 1/16) оценивается по интервалам между нотами
относительно локального beatLength. Это именно оценка: в карте могут
быть смешанные ритмы, слайдеры и нестандартные снапы.
"""

from __future__ import annotations

from pathlib import Path
from typing import Dict, List, Optional, Tuple

DIVISORS = (1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 16)


def _number(value: str) -> Optional[float]:
    try:
        return float(value.strip())
    except (TypeError, ValueError):
        return None


def analyze_beatmap_tempo(path: Path) -> Optional[Dict[str, object]]:
    timing: List[Tuple[float, float]] = []
    times: List[int] = []
    section = ""

    try:
        with Path(path).open("r", encoding="utf-8-sig", errors="ignore") as fh:
            for line in fh:
                stripped = line.strip()
                if not stripped or stripped.startswith("//"):
                    continue
                if stripped.startswith("[") and stripped.endswith("]"):
                    section = stripped[1:-1].strip().lower()
                    continue

                if section == "timingpoints":
                    parts = stripped.split(",")
                    if len(parts) < 2:
                        continue
                    time_ms = _number(parts[0])
                    beat_length = _number(parts[1])
                    if time_ms is None or beat_length is None or beat_length <= 0:
                        continue
                    uninherited = True
                    if len(parts) >= 7:
                        uninherited = parts[6].strip() != "0"
                    if uninherited:
                        timing.append((time_ms, beat_length))

                elif section == "hitobjects":
                    parts = stripped.split(",")
                    if len(parts) < 4:
                        continue
                    time_ms = _number(parts[2])
                    try:
                        kind = int(parts[3])
                    except ValueError:
                        kind = 0
                    if time_ms is None or (kind & 8):
                        continue
                    times.append(int(round(time_ms)))
    except OSError:
        return None

    timing.sort(key=lambda item: item[0])
    times = sorted(set(times))
    if not timing:
        return None

    last_time = max(times) if times else timing[-1][0]
    first_time = times[0] if times else timing[0][0]
    weighted: Dict[float, float] = {}
    bpm_segments: List[Dict[str, object]] = []
    for index, (start, beat_length) in enumerate(timing):
        if index + 1 < len(timing):
            end = timing[index + 1][0]
        else:
            end = max(last_time, start)
        duration = max(0.0, end - start)
        bpm = round(60000.0 / beat_length, 2)
        weighted[bpm] = weighted.get(bpm, 0.0) + duration
        if bpm_segments and abs(float(bpm_segments[-1]["bpm"]) - bpm) < 0.05:
            bpm_segments[-1]["end_ms"] = int(max(int(bpm_segments[-1]["end_ms"]), round(end)))
        else:
            bpm_segments.append({
                "start_ms": int(max(0, round(start))),
                "end_ms": int(max(0, round(end))),
                "bpm": bpm,
            })

    used_bpms = [
        bpm for bpm, duration in weighted.items()
        if duration >= 500.0
    ]
    if not used_bpms:
        used_bpms = [
            60000.0 / beat for _, beat in timing if beat > 0
        ]
    if not used_bpms:
        return None
    main_bpm = max(weighted, key=weighted.get) if weighted else used_bpms[0]

    divisor_counts: Dict[int, int] = {}
    ratios: List[float] = []
    t_idx = 0
    t_len = len(timing)
    cur_beat: Optional[float] = None
    for previous, current in zip(times, times[1:]):
        while t_idx < t_len and timing[t_idx][0] <= previous:
            cur_beat = timing[t_idx][1]
            t_idx += 1
        delta = current - previous
        if delta < 30 or delta > 1500 or not cur_beat:
            continue
        ratio = cur_beat / delta
        if not 0.4 <= ratio <= 20:
            continue
        ratios.append(ratio)
        nearest = min(DIVISORS, key=lambda divisor: abs(divisor - ratio))
        if abs(nearest - ratio) / nearest <= 0.12:
            divisor_counts[nearest] = divisor_counts.get(nearest, 0) + 1
    divisor = (
        max(divisor_counts, key=divisor_counts.get) if divisor_counts else None
    )
    if ratios:
        ratios.sort()
        index = min(len(ratios) - 1, max(0, int(len(ratios) * 0.9) - 1))
        fast_ratio = ratios[index]
        fast_divisor = min(
            DIVISORS, key=lambda value: abs(value - fast_ratio)
        )
        divisor_label = f"1/{fast_divisor}"
        if abs(fast_divisor - fast_ratio) / fast_divisor <= 0.12:
            divisor = fast_divisor
    else:
        divisor_label = f"1/{divisor}" if divisor else ""

    peak_nps = 0
    right = 0
    for left, start in enumerate(times):
        if right < left:
            right = left
        while right < len(times) and times[right] - start < 1000:
            right += 1
        peak_nps = max(peak_nps, right - left)

    total_span_ms = max(1000, int(max(last_time, timing[-1][0]) - min(first_time, timing[0][0])))
    bin_ms = max(1000, total_span_ms // 72)
    t0 = max(0, int(min(first_time, timing[0][0])))
    t_end = max(t0 + bin_ms, int(max(last_time, timing[-1][0])))
    nps_series: List[Tuple[int, float, float]] = []
    hit_idx = 0
    n_hits = len(times)
    seg_idx = 0
    n_segs = len(bpm_segments)
    cur_start = t0
    while cur_start < t_end and len(nps_series) < 90:
        cur_end = min(t_end, cur_start + bin_ms)
        while hit_idx < n_hits and times[hit_idx] < cur_start:
            hit_idx += 1
        cnt = 0
        scan = hit_idx
        while scan < n_hits and times[scan] < cur_end:
            cnt += 1
            scan += 1
        mid_ms = (cur_start + cur_end) // 2
        while seg_idx + 1 < n_segs and int(bpm_segments[seg_idx + 1]["start_ms"]) <= mid_ms:
            seg_idx += 1
        local_bpm = float(bpm_segments[seg_idx]["bpm"]) if n_segs else float(main_bpm)
        local_nps = cnt / max(0.25, (cur_end - cur_start) / 1000.0)
        nps_series.append((mid_ms, round(local_nps, 2), round(local_bpm, 2)))
        cur_start = cur_end

    active_sec = max(1.0, (last_time - first_time) / 1000.0) if len(times) >= 2 else 1.0
    avg_nps = round(len(times) / active_sec, 2) if times else 0.0

    return {
        "bpm_min": round(min(used_bpms), 2),
        "bpm_max": round(max(used_bpms), 2),
        "bpm_main": round(float(main_bpm), 2),
        "divisor": divisor,
        "divisor_label": divisor_label,
        "peak_nps": int(peak_nps),
        "peak_bpm": int(round(peak_nps * 60)) if peak_nps else 0,
        "avg_nps": avg_nps,
        "hits": len(times),
        "duration_ms": int(max(last_time, timing[-1][0])),
        "bpm_segments": bpm_segments,
        "nps_series": nps_series,
    }
