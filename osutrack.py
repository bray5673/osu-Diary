"""
Статистика профиля osu! + ежедневная синхронизация с osu!track.

Источники (по убыванию приоритета):
  1. Официальный osu! API v2 — если в config.json заданы osu_client_id
     и osu_client_secret (OAuth-приложение, grant client_credentials).
     GET https://osu.ppy.sh/api/v2/users/{id|@nick}/osu
  2. Публичная страница профиля osu.ppy.sh — без ключей и регистрации.
     На ней тот же объект statistics, что отдаёт API.
  3. osu!track API — история снимков pp/ранга/точности.

Раз в сутки воркер также делает POST /update в osu!track, чтобы тот
забрал свежую статистику с сайта osu! (это и есть «закидывание»).
"""

from __future__ import annotations

import html as html_lib
import json
import re
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from datetime import date, datetime
from pathlib import Path
from typing import Callable, Dict, Optional, Tuple

from playlog_core import PlayDB, append_log


OSUTRACK_BASE = "https://osutrack-api.ameo.dev"
OSU_BASE = "https://osu.ppy.sh"
OAUTH_TOKEN_URL = OSU_BASE + "/oauth/token"
USER_AGENT = "osu-play-log/1.0 (+https://github.com/)"
UPDATE_RETRY_SECONDS = 2 * 60 * 60
STATS_RETRY_SECONDS = 60 * 60
CHECK_INTERVAL_SECONDS = 30 * 60

_TOKEN_CACHE: Dict[Tuple[str, str], Tuple[str, float]] = {}

OSU_REQUEST_INTERVAL = 1.05
_OSU_RATE_LOCK = threading.Lock()
_OSU_LAST_REQUEST = 0.0


class OnlineError(Exception):
    pass


def _throttle_osu(url: str) -> None:
    try:
        host = (urllib.parse.urlsplit(url).hostname or "").lower()
    except ValueError:
        return
    if host not in ("osu.ppy.sh", "api.osu.ppy.sh"):
        return
    global _OSU_LAST_REQUEST
    with _OSU_RATE_LOCK:
        wait = OSU_REQUEST_INTERVAL - (time.time() - _OSU_LAST_REQUEST)
        if wait > 0:
            time.sleep(wait)
        _OSU_LAST_REQUEST = time.time()


def _fetch_url(
    url: str,
    headers: Optional[Dict[str, str]] = None,
    timeout: int = 60,
    data: Optional[bytes] = None,
    method: Optional[str] = None,
) -> bytes:
    _throttle_osu(url)
    request_headers = {"User-Agent": USER_AGENT, "Accept": "*/*"}
    if headers:
        request_headers.update(headers)
    request = urllib.request.Request(
        url, data=data, headers=request_headers, method=method
    )
    try:
        with urllib.request.urlopen(request, timeout=timeout) as response:
            return response.read()
    except urllib.error.HTTPError as exc:
        body = ""
        try:
            body = exc.read().decode("utf-8", "replace")[:300]
        except Exception:
            pass
        retry = exc.headers.get("Retry-After") if exc.headers else None
        suffix = f" (Retry-After: {retry})" if retry else ""
        raise OnlineError(f"HTTP {exc.code}{suffix}: {body}".strip()) from None
    except (urllib.error.URLError, TimeoutError, OSError) as exc:
        raise OnlineError(f"Сеть недоступна: {exc}") from None


def _request(
    method: str,
    path: str,
    params: Optional[Dict[str, object]] = None,
    timeout: int = 60,
) -> object:
    url = OSUTRACK_BASE + path
    if params:
        url += "?" + urllib.parse.urlencode(params)
    raw = _fetch_url(
        url,
        headers={"Accept": "application/json"},
        timeout=timeout,
        method=method,
    )
    if not raw:
        return {}
    try:
        return json.loads(raw.decode("utf-8", "replace"))
    except ValueError as exc:
        raise OnlineError(f"osu!track вернул не JSON: {exc}") from None


def update_user(user_id: str, mode: int = 0, timeout: int = 60) -> dict:
    result = _request(
        "POST", "/update",
        {"user": str(user_id), "mode": int(mode)},
        timeout=timeout,
    )
    if not isinstance(result, dict):
        raise OnlineError("osu!track вернул неожиданный ответ на update")
    if result.get("exists") is False:
        raise OnlineError("osu!track не нашёл такого игрока")
    return result


def fetch_hiscores(user_id: str, mode: int = 0) -> list:
    """Официальные PP лучших скоров через osu!track API."""
    data = _request(
        "GET",
        "/hiscores",
        {"user": str(user_id), "mode": int(mode)},
    )
    return data if isinstance(data, list) else []


def stats_history(user_id: str, mode: int = 0, timeout: int = 30) -> list:
    result = _request(
        "GET", "/stats_history",
        {"user": str(user_id), "mode": int(mode)},
        timeout=timeout,
    )
    if isinstance(result, dict):
        if result.get("status") and result.get("status") != 200:
            raise OnlineError(str(result.get("message") or "ошибка osu!track"))
        return []
    return result if isinstance(result, list) else []


def _number(value) -> Optional[float]:
    if value is None or value == "":
        return None
    try:
        return float(value)
    except (TypeError, ValueError):
        return None


def _integer(value) -> Optional[int]:
    number = _number(value)
    return int(number) if number is not None else None


def snapshot_from_history(
    history: list,
    user_id: str,
    username: str = "",
    mode: int = 0,
) -> Optional[dict]:
    if not history:
        return None
    item = history[-1]
    if not isinstance(item, dict):
        return None

    timestamp = str(item.get("timestamp") or "")
    if timestamp:
        fetched_at = timestamp[:19].replace("T", " ")
        day = timestamp[:10]
    else:
        fetched_at = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        day = date.today().isoformat()

    level = _number(item.get("level"))
    return {
        "user_key": (username or user_id).casefold(),
        "user_id": str(user_id),
        "username": username or "",
        "mode": int(mode),
        "day": day,
        "pp": _number(item.get("pp_raw")),
        "global_rank": _integer(item.get("pp_rank")),
        "country_rank": None,
        "accuracy": _number(item.get("accuracy")),
        "playcount": _integer(item.get("playcount")),
        "ranked_score": _integer(item.get("ranked_score")),
        "total_score": _integer(item.get("total_score")),
        "level": level,
        "play_time": None,
        "total_hits": None,
        "maximum_combo": None,
        "count300": _integer(item.get("count300")),
        "count100": _integer(item.get("count100")),
        "count50": _integer(item.get("count50")),
        "countmiss": None,
        "grade_ss": _integer(item.get("count_rank_ss")),
        "grade_ssh": None,
        "grade_s": _integer(item.get("count_rank_s")),
        "grade_sh": None,
        "grade_a": _integer(item.get("count_rank_a")),
        "source": "osutrack",
        "fetched_at": fetched_at,
    }


def _oauth_token(client_id: str, client_secret: str, timeout: int = 30) -> str:
    key = (client_id, client_secret)
    cached = _TOKEN_CACHE.get(key)
    now = time.time()
    if cached and cached[1] > now + 60:
        return cached[0]

    body = urllib.parse.urlencode({
        "client_id": client_id,
        "client_secret": client_secret,
        "grant_type": "client_credentials",
        "scope": "public",
    }).encode("utf-8")
    raw = _fetch_url(
        OAUTH_TOKEN_URL,
        headers={
            "Accept": "application/json",
            "Content-Type": "application/x-www-form-urlencoded",
        },
        timeout=timeout,
        data=body,
        method="POST",
    )
    try:
        payload = json.loads(raw.decode("utf-8", "replace"))
    except ValueError as exc:
        raise OnlineError(f"osu! OAuth вернул не JSON: {exc}") from None
    token = str(payload.get("access_token") or "")
    if not token:
        raise OnlineError("osu! OAuth не выдал access_token")
    try:
        expires = float(payload.get("expires_in") or 3600)
    except (TypeError, ValueError):
        expires = 3600.0
    _TOKEN_CACHE[key] = (token, now + expires)
    return token


def _user_path(user: str) -> str:
    value = str(user).strip()
    if value.startswith("@"):
        return "@" + urllib.parse.quote(value[1:], safe="")
    if value.isdigit():
        return value
    return "@" + urllib.parse.quote(value, safe="")


def _snapshot_from_user(user: dict, source: str, mode: int = 0) -> dict:
    stats = user.get("statistics")
    if not isinstance(stats, dict):
        stats = {}
    username = str(user.get("username") or "").strip()
    user_id = str(user.get("id") or "")
    user_key = username.casefold() or user_id or "local"

    accuracy = _number(stats.get("hit_accuracy"))
    if accuracy is None:
        raw_accuracy = _number(stats.get("accuracy"))
        if raw_accuracy is not None:
            accuracy = raw_accuracy * 100.0

    level_value = None
    level_obj = stats.get("level")
    if isinstance(level_obj, dict):
        current = _number(level_obj.get("current"))
        progress = _number(level_obj.get("progress"))
        if current is not None:
            level_value = current + (progress or 0.0) / 100.0
    else:
        level_value = _number(level_obj)

    grades = stats.get("grade_counts")
    if not isinstance(grades, dict):
        grades = {}

    country_rank = _integer(stats.get("country_rank"))
    if country_rank is None:
        rank_obj = stats.get("rank")
        if isinstance(rank_obj, dict):
            country_rank = _integer(rank_obj.get("country"))

    team_obj = user.get("team")
    team_id = 0
    team_name = ""
    team_short_name = ""
    team_flag_url = ""
    if isinstance(team_obj, dict):
        team_id = _integer(team_obj.get("id")) or 0
        team_name = str(team_obj.get("name") or "")
        team_short_name = str(team_obj.get("short_name") or "")
        team_flag_url = str(team_obj.get("flag_url") or "")

    fetched_at = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    return {
        "user_key": user_key,
        "user_id": user_id,
        "username": username,
        "avatar_url": str(user.get("avatar_url") or ""),
        "cover_url": str(
            user.get("cover_url")
            or (user.get("cover") or {}).get("url")
            or ""
        ),
        "country_code": str(
            user.get("country_code")
            or (user.get("country") or {}).get("code")
            or ""
        ).upper(),
        "team_id": team_id,
        "team_name": team_name,
        "team_short_name": team_short_name,
        "team_flag_url": team_flag_url,
        "mode": int(mode),
        "day": date.today().isoformat(),
        "pp": _number(stats.get("pp")),
        "global_rank": _integer(stats.get("global_rank")),
        "country_rank": country_rank,
        "accuracy": accuracy,
        "playcount": _integer(stats.get("play_count")),
        "ranked_score": _integer(stats.get("ranked_score")),
        "total_score": _integer(stats.get("total_score")),
        "level": level_value,
        "play_time": _integer(stats.get("play_time")),
        "total_hits": _integer(stats.get("total_hits")),
        "maximum_combo": _integer(stats.get("maximum_combo")),
        "count300": _integer(stats.get("count_300")),
        "count100": _integer(stats.get("count_100")),
        "count50": _integer(stats.get("count_50")),
        "countmiss": _integer(stats.get("count_miss")),
        "grade_ss": _integer(grades.get("ss")),
        "grade_ssh": _integer(grades.get("ssh")),
        "grade_s": _integer(grades.get("s")),
        "grade_sh": _integer(grades.get("sh")),
        "grade_a": _integer(grades.get("a")),
        "source": source,
        "fetched_at": fetched_at,
    }


def fetch_profile_api(
    user: str,
    client_id: str,
    client_secret: str,
    mode: int = 0,
    timeout: int = 60,
) -> dict:
    token = _oauth_token(client_id, client_secret)
    url = f"{OSU_BASE}/api/v2/users/{_user_path(user)}/osu"
    raw = _fetch_url(
        url,
        headers={
            "Accept": "application/json",
            "Authorization": f"Bearer {token}",
        },
        timeout=timeout,
    )
    try:
        payload = json.loads(raw.decode("utf-8", "replace"))
    except ValueError as exc:
        raise OnlineError(f"osu! API вернул не JSON: {exc}") from None
    if not isinstance(payload, dict):
        raise OnlineError("osu! API вернул неожиданный ответ")
    if not payload.get("id"):
        message = payload.get("error") or payload.get("message") or "игрок не найден"
        raise OnlineError(str(message))
    return _snapshot_from_user(payload, "osu-api", mode)


def fetch_profile_public(user: str, mode: int = 0, timeout: int = 60) -> dict:
    value = str(user).strip().lstrip("@")
    if not value:
        raise OnlineError("не указан ник osu!")
    url = f"{OSU_BASE}/users/{urllib.parse.quote(value, safe='')}?mode=osu"
    raw = _fetch_url(
        url,
        headers={
            "Accept": "text/html,application/xhtml+xml",
            "Accept-Language": "en",
        },
        timeout=timeout,
    )
    text = raw.decode("utf-8", "replace")
    match = re.search(r'data-initial-data="([^"]+)"', text)
    if not match:
        if "not found" in text.lower() or "не найден" in text.lower():
            raise OnlineError("профиль osu! не найден")
        raise OnlineError("на странице профиля osu! нет данных статистики")
    try:
        payload = json.loads(html_lib.unescape(match.group(1)))
    except ValueError as exc:
        raise OnlineError(f"не удалось разобрать профиль osu!: {exc}") from None
    user_obj = payload.get("user") if isinstance(payload, dict) else None
    if not isinstance(user_obj, dict) or not user_obj.get("id"):
        raise OnlineError("профиль osu! вернул пустые данные")
    return _snapshot_from_user(user_obj, "osu-profile", mode)


_CUSTOM_PROFILE_ID = re.compile(r"/(?:u|users)/(\d+)", re.IGNORECASE)
_CUSTOM_QUERY_ID = re.compile(r"[?&]id=(\d+)")


def _custom_server_parts(url: str) -> Tuple[str, str, str]:
    value = str(url or "").strip()
    if not value:
        raise OnlineError("не указан адрес приватного сервера")
    if "://" not in value:
        value = "https://" + value
    parsed = urllib.parse.urlsplit(value)
    host = (parsed.hostname or "").lower()
    if not host:
        raise OnlineError("неверный адрес приватного сервера")
    base = f"{parsed.scheme or 'https'}://{parsed.netloc}".rstrip("/")
    if base.endswith("/api/v1"):
        base = base[:-7].rstrip("/")
    profile_id = ""
    match = _CUSTOM_PROFILE_ID.search(parsed.path or "")
    if not match:
        match = _CUSTOM_QUERY_ID.search(parsed.query or "")
    if match:
        profile_id = match.group(1)
    return base, host, profile_id


def _custom_json(url: str, timeout: int) -> dict:
    raw = _fetch_url(
        url,
        headers={"Accept": "application/json", "Accept-Language": "en"},
        timeout=timeout,
    )
    try:
        payload = json.loads(raw.decode("utf-8", "replace"))
    except ValueError as exc:
        raise OnlineError(f"сервер вернул не JSON: {exc}") from None
    if not isinstance(payload, dict):
        raise OnlineError("сервер вернул неожиданный ответ")
    code = payload.get("code")
    if code is not None:
        try:
            if int(code) != 200:
                message = payload.get("message") or f"код {code}"
                raise OnlineError(str(message))
        except (TypeError, ValueError):
            pass
    return payload


def _custom_resolve_user_id(
    base: str, profile_id: str, username: str, timeout: int
) -> str:
    user_id = str(profile_id or "").strip()
    if user_id:
        return user_id
    username = str(username or "").strip().lstrip("@")
    if not username:
        raise OnlineError("не указан ник на приватном сервере")
    name = urllib.parse.quote(username, safe="")
    try:
        payload = _custom_json(
            f"{base}/api/v1/users/whatid?name={name}", timeout
        )
        user_id = str(payload.get("id") or "")
    except OnlineError:
        payload = _custom_json(
            f"{base}/api/v1/users?name={name}", timeout
        )
        user_id = str(payload.get("id") or "")
    if not user_id:
        raise OnlineError("игрок не найден на приватном сервере")
    return user_id


def fetch_custom_profile(
    server_url: str, user: str, timeout: int = 60
) -> dict:
    """Профиль с приватного сервера (Akatsuki/Ripple-совместимый API)."""
    base, host, profile_id = _custom_server_parts(server_url)
    username = str(user or "").strip().lstrip("@")
    user_id = _custom_resolve_user_id(
        base, profile_id, username, timeout
    )

    full = _custom_json(
        f"{base}/api/v1/users/full?id={urllib.parse.quote(str(user_id))}",
        timeout,
    )
    username = str(full.get("username") or username or "").strip()
    if not username:
        raise OnlineError("сервер не вернул имя игрока")

    groups = full.get("stats")
    candidates = []
    if isinstance(groups, list):
        for index, group in enumerate(groups):
            if not isinstance(group, dict):
                continue
            std = group.get("std")
            if isinstance(std, dict):
                candidates.append((index, std))
    if not candidates:
        raise OnlineError("сервер не вернул статистику osu!std")

    def rank_key(item: Tuple[int, dict]) -> Tuple[float, int]:
        std = item[1]
        try:
            pp = float(std.get("pp") or 0)
        except (TypeError, ValueError):
            pp = 0.0
        try:
            plays = int(std.get("playcount") or 0)
        except (TypeError, ValueError):
            plays = 0
        return pp, plays

    vanilla = [item for item in candidates if item[0] == 0]
    mode_index, std = vanilla[0] if vanilla else max(
        candidates, key=rank_key
    )
    mode_names = ("vanilla", "relax", "autopilot")
    mode_name = (
        mode_names[mode_index]
        if mode_index < len(mode_names)
        else f"mode{mode_index}"
    )
    pp_value = _number(std.get("pp"))
    if mode_name in ("relax", "autopilot"):
        pp_value = None
    grades = std.get("grades")
    if not isinstance(grades, dict):
        grades = {}

    clean_host = host[4:] if host.startswith("www.") else host
    avatar_url = f"https://a.{clean_host}/{user_id}"
    return {
        "user_key": username.casefold() or str(user_id),
        "user_id": str(user_id),
        "username": username,
        "avatar_url": avatar_url,
        "cover_url": str(full.get("cover_url") or ""),
        "country_code": str(full.get("country") or "").upper(),
        "mode": 0,
        "day": date.today().isoformat(),
        "pp": pp_value,
        "global_rank": _integer(std.get("global_leaderboard_rank")),
        "country_rank": _integer(std.get("country_leaderboard_rank")),
        "accuracy": _number(std.get("accuracy")),
        "playcount": _integer(std.get("playcount")),
        "ranked_score": _integer(std.get("ranked_score")),
        "total_score": _integer(std.get("total_score")),
        "level": _number(std.get("level")),
        "play_time": _integer(std.get("playtime")),
        "total_hits": _integer(std.get("total_hits")),
        "maximum_combo": _integer(std.get("max_combo")),
        "count300": None,
        "count100": None,
        "count50": None,
        "countmiss": None,
        "grade_ss": _integer(grades.get("x_count")),
        "grade_ssh": _integer(grades.get("xh_count")),
        "grade_s": _integer(grades.get("s_count")),
        "grade_sh": _integer(grades.get("sh_count")),
        "grade_a": _integer(grades.get("a_count")),
        "source": f"custom:{host}:{mode_name}",
        "fetched_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
    }


def fetch_custom_monthly_playcounts(
    server_url: str, user: str, timeout: int = 60
) -> Dict[str, int]:
    """Игры по месяцам с приватного сервера (Akatsuki home API)."""
    base, _host, profile_id = _custom_server_parts(server_url)
    username = str(user or "").strip().lstrip("@")
    user_id = _custom_resolve_user_id(
        base, profile_id, username, timeout
    )
    payload = _custom_json(
        f"{base}/api/v1/users/home?id={urllib.parse.quote(user_id)}"
        f"&rx=0&utc_offset=0",
        timeout,
    )
    days = payload.get("days")
    months: Dict[str, int] = {}
    if isinstance(days, list):
        for item in days:
            if not isinstance(item, dict):
                continue
            try:
                day = int(item.get("day") or 0)
                plays = int(item.get("plays") or 0)
            except (TypeError, ValueError):
                continue
            if day <= 0 or plays <= 0:
                continue
            try:
                moment = datetime.utcfromtimestamp(day * 86400)
            except (OverflowError, OSError, ValueError):
                continue
            key = moment.strftime("%Y-%m")
            months[key] = months.get(key, 0) + plays
    return months


def fetch_most_played(
    user_id: str, limit: int = 10, timeout: int = 60
) -> list:
    """Топ карт с сайта osu! — публичный профиль, без OAuth."""
    value = str(user_id or "").strip().lstrip("@")
    if not value.isdigit():
        raise OnlineError("для топа карт нужен числовой ID osu!")
    url = (
        f"{OSU_BASE}/users/{value}/beatmapsets/most_played"
        f"?limit={max(1, min(50, int(limit)))}"
    )
    raw = _fetch_url(
        url,
        headers={"Accept": "application/json", "Accept-Language": "en"},
        timeout=timeout,
    )
    try:
        payload = json.loads(raw.decode("utf-8", "replace"))
    except ValueError as exc:
        raise OnlineError(f"osu! вернул не JSON: {exc}") from None
    if not isinstance(payload, list):
        raise OnlineError("osu! вернул неожиданный топ карт")
    maps = []
    for item in payload:
        if not isinstance(item, dict):
            continue
        beatmap = item.get("beatmap")
        if not isinstance(beatmap, dict):
            beatmap = {}
        beatmapset = item.get("beatmapset")
        if not isinstance(beatmapset, dict):
            beatmapset = {}
        try:
            count = int(item.get("count") or 0)
        except (TypeError, ValueError):
            count = 0
        try:
            beatmap_id = int(
                item.get("beatmap_id") or beatmap.get("id") or 0
            )
        except (TypeError, ValueError):
            beatmap_id = 0
        try:
            set_id = int(
                beatmap.get("beatmapset_id") or beatmapset.get("id") or 0
            )
        except (TypeError, ValueError):
            set_id = 0
        stars = beatmap.get("difficulty_rating")
        try:
            stars = float(stars) if stars is not None else None
        except (TypeError, ValueError):
            stars = None
        maps.append({
            "count": count,
            "beatmap_id": beatmap_id,
            "set_id": set_id,
            "artist": str(beatmapset.get("artist") or ""),
            "title": str(beatmapset.get("title") or ""),
            "diff": str(beatmap.get("version") or ""),
            "mode": str(beatmap.get("mode") or "osu"),
            "stars": stars,
            "status": str(beatmap.get("status") or ""),
        })
    return maps


def fetch_profile(
    user: str,
    client_id: str = "",
    client_secret: str = "",
    mode: int = 0,
) -> dict:
    errors = []
    if client_id and client_secret:
        try:
            return fetch_profile_api(user, client_id, client_secret, mode)
        except OnlineError as exc:
            errors.append(f"API: {exc}")
    try:
        return fetch_profile_public(user, mode)
    except OnlineError as exc:
        errors.append(f"профиль: {exc}")
    raise OnlineError("; ".join(errors))


def fetch_monthly_playcounts(
    user_id: str,
    mode: int = 0,
    timeout: int = 60,
) -> list:
    """История «игр по месяцам» с сайта osu! (без OAuth)."""
    value = str(user_id or "").strip().lstrip("@")
    if not value:
        raise OnlineError("не указан ID osu!")
    mode_name = ("osu", "taiko", "fruits", "mania")
    try:
        mode_name = mode_name[int(mode)]
    except (IndexError, ValueError):
        mode_name = "osu"
    url = (
        f"{OSU_BASE}/users/{urllib.parse.quote(value, safe='')}"
        f"/extra-pages/historical?mode={mode_name}"
    )
    raw = _fetch_url(
        url,
        headers={
            "Accept": "application/json",
            "X-Requested-With": "XMLHttpRequest",
            "Referer": f"{OSU_BASE}/users/{urllib.parse.quote(value, safe='')}",
        },
        timeout=timeout,
    )
    try:
        payload = json.loads(raw.decode("utf-8", "replace"))
    except ValueError as exc:
        raise OnlineError(f"osu! вернул не JSON: {exc}") from None
    monthly = payload.get("monthly_playcounts") if isinstance(payload, dict) else None
    if not isinstance(monthly, list):
        raise OnlineError("на сайте osu! нет истории игр по месяцам")
    return monthly


class OnlineWorker(threading.Thread):
    """Раз в сутки обновляет профиль osu! и статистику в osu!track."""

    def __init__(
        self,
        db_path: Path,
        user: str,
        client_id: str = "",
        client_secret: str = "",
        mode: int = 0,
        enabled: bool = True,
        sync_osutrack: bool = True,
        on_event: Optional[Callable[[str, object], None]] = None,
        log_path: Optional[Path] = None,
    ):
        super().__init__(name="osu-playlog-online", daemon=True)
        self.db_path = Path(db_path)
        self.user = str(user or "").strip()
        self.client_id = str(client_id or "").strip()
        self.client_secret = str(client_secret or "").strip()
        self.mode = int(mode)
        self.enabled = bool(enabled)
        self.sync_osutrack = bool(sync_osutrack)
        self.on_event = on_event
        self.log_path = log_path
        self.stop_event = threading.Event()
        self.wake_event = threading.Event()
        self.force = False

    def request_update(self) -> None:
        self.force = True
        self.wake_event.set()

    def stop_worker(self) -> None:
        self.stop_event.set()
        self.wake_event.set()

    def _emit(self, kind: str, payload: object) -> None:
        if self.on_event is not None:
            self.on_event(kind, payload)

    def _log(self, message: str) -> None:
        if self.log_path:
            append_log(self.log_path, message)

    @staticmethod
    def _float_meta(db: PlayDB, key: str) -> float:
        try:
            return float(db.get_meta(key, "0") or 0)
        except (TypeError, ValueError):
            return 0.0

    def _resolve_user_id(self, db: PlayDB, snapshot: Optional[dict]) -> str:
        if snapshot and snapshot.get("user_id"):
            return str(snapshot["user_id"])
        known = db.get_meta("osu_user_id", "") or db.get_meta("osutrack_user_id", "")
        if known:
            return known
        if self.user.isdigit():
            return self.user
        return ""

    def _save_history(
        self, db: PlayDB, user_id: str, username: str, skip_today: bool = False
    ) -> int:
        """Один раз заливает старую историю osu!track в snapshots."""
        if db.get_meta("osutrack_backfill_done") == "1" or not user_id:
            return 0
        try:
            history = stats_history(user_id, self.mode)
        except OnlineError as exc:
            self._log(f"osu!track history error: {exc}")
            return 0
        if not history:
            db.set_meta("osutrack_backfill_done", "1")
            return 0
        today = date.today().isoformat()
        saved = 0
        for item in history:
            snapshot = snapshot_from_history(
                [item], user_id, username, self.mode
            )
            if snapshot is None:
                continue
            if skip_today and snapshot.get("day") == today:
                continue
            db.save_profile_snapshot(snapshot)
            saved += 1
        db.set_meta("osutrack_backfill_done", "1")
        self._log(f"osu!track history: загружено {saved} снимков")
        return saved

    def _sync_official_pp(
        self, db: PlayDB, user_id: str, today: str
    ) -> None:
        if db.get_meta("pp_official_day", "") == today:
            return
        try:
            rows = fetch_hiscores(user_id, self.mode)
        except OnlineError as exc:
            self._log(f"official PP error: {exc}")
            return
        updated = 0
        try:
            for item in rows:
                if not isinstance(item, dict):
                    continue
                try:
                    score = int(item.get("score") or 0)
                    mods = int(item.get("mods") or 0)
                    pp = float(item.get("pp") or 0)
                except (TypeError, ValueError):
                    continue
                if score <= 0 or pp <= 0:
                    continue
                cursor = db.conn.execute(
                    "UPDATE plays SET pp=?, pp_checked=1 "
                    "WHERE score=? AND mods=? AND mode=?",
                    (round(pp, 2), score, mods, self.mode),
                )
                updated += max(0, int(cursor.rowcount or 0))
            db.conn.commit()
            db.set_meta("pp_official_day", today)
            if updated:
                self._log(f"official PP: {updated} скоров")
                self._emit("pp_official", {"count": updated})
        except Exception as exc:
            self._log(f"official PP DB error: {exc}")

    def _cycle(self, db: PlayDB) -> None:
        if not self.enabled or not self.user:
            return
        today = date.today().isoformat()
        now = time.time()

        stats_day = db.get_meta("osu_profile_day", "")
        last_stats_attempt = self._float_meta(db, "osu_profile_last_attempt")
        stats_due = (
            self.force
            or stats_day != today
            or now - last_stats_attempt >= STATS_RETRY_SECONDS
        )

        snapshot: Optional[dict] = None
        if stats_due:
            self.force = False
            db.set_meta("osu_profile_last_attempt", str(now))
            self._emit("status", "Обновляю статистику osu!…")
            try:
                snapshot = fetch_profile(
                    self.user, self.client_id, self.client_secret, self.mode
                )
                db.save_profile_snapshot(snapshot)
                db.set_meta("osu_profile_day", today)
                db.set_meta(
                    "osu_profile_last_success",
                    datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
                )
                db.set_meta("osu_profile_last_error", "")
                if snapshot.get("user_id"):
                    db.set_meta("osu_user_id", str(snapshot["user_id"]))
                if snapshot.get("username"):
                    db.set_meta("osu_username", str(snapshot["username"]))
                self._log(
                    "osu! profile: "
                    f"{snapshot.get('username')}, {snapshot.get('pp')} pp, "
                    f"rank {snapshot.get('global_rank')}"
                )
                self._emit("snapshot", snapshot)
            except OnlineError as exc:
                db.set_meta("osu_profile_last_error", str(exc))
                self._log(f"osu! profile error: {exc}")
                self._emit("error", f"Профиль osu!: {exc}")

            monthly_user_id = str(
                (snapshot or {}).get("user_id")
                or db.get_meta("osu_user_id", "")
            )
            if monthly_user_id:
                try:
                    monthly = fetch_monthly_playcounts(
                        monthly_user_id, self.mode
                    )
                    user_key = str(
                        (snapshot or {}).get("user_key")
                        or (snapshot or {}).get("username", "").casefold()
                        or db.get_meta("osu_username", "").casefold()
                        or monthly_user_id
                    )
                    saved = db.save_monthly_playcounts(
                        user_key, monthly
                    )
                    db.set_meta("osu_monthly_day", today)
                    self._log(
                        f"osu! monthly: {saved} месяцев"
                    )
                    self._emit("monthly", {"saved": saved})
                except OnlineError as exc:
                    self._log(f"osu! monthly error: {exc}")

        user_id = self._resolve_user_id(db, snapshot)
        if user_id:
            db.set_meta("osu_user_id", user_id)
            self._sync_official_pp(db, user_id, today)
        username = str(
            (snapshot or {}).get("username")
            or db.get_meta("osu_username", "")
        )

        update_day = db.get_meta("osutrack_update_day", "")
        last_update_attempt = self._float_meta(db, "osutrack_last_attempt")
        update_due = (
            self.sync_osutrack
            and bool(user_id)
            and update_day != today
            and now - last_update_attempt >= UPDATE_RETRY_SECONDS
        )
        if update_due:
            db.set_meta("osutrack_last_attempt", str(now))
            self._emit("status", "Отправляю статистику в osu!track…")
            try:
                result = update_user(user_id, self.mode)
                returned = str(result.get("username") or "")
                if returned and returned != username:
                    username = returned
                    db.set_meta("osu_username", returned)
                db.set_meta("osutrack_update_day", today)
                db.set_meta(
                    "osutrack_last_success",
                    datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
                )
                db.set_meta("osutrack_last_error", "")
                self._log(f"osu!track: update OK ({returned or user_id})")
                self._emit("status", f"osu!track обновлён: {returned or user_id}")
            except OnlineError as exc:
                db.set_meta("osutrack_last_error", str(exc))
                self._log(f"osu!track update error: {exc}")
                self._emit("error", f"osu!track: {exc}")

        if user_id and self.sync_osutrack:
            saved = self._save_history(
                db, user_id, username, skip_today=snapshot is not None
            )
            if saved and snapshot is None:
                latest = db.latest_profile_snapshot()
                if latest:
                    self._emit("snapshot", latest)

    def run(self) -> None:
        db: Optional[PlayDB] = None
        try:
            db = PlayDB(self.db_path)
            while not self.stop_event.is_set():
                try:
                    self._cycle(db)
                except Exception as exc:
                    self._log(f"online worker error: {exc}")
                self.wake_event.wait(CHECK_INTERVAL_SECONDS)
                self.wake_event.clear()
        finally:
            if db is not None:
                db.close()
