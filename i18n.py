"""Простая локализация: русский текст -> перевод из lang/<код>.json."""

from __future__ import annotations

import functools
import json
import re
from pathlib import Path
from typing import Dict, List

import tkinter as tk
from tkinter import messagebox, ttk

LANG_DIR = Path(__file__).resolve().parent / "lang"
_CURRENT: Dict[str, str] = {}
_REVERSE: Dict[str, str] = {}
_CURRENT_CODE = "ru"
_INSTALLED = False

_WEEKDAYS_SHORT = {
    "пн": "Mon", "вт": "Tue", "ср": "Wed", "чт": "Thu",
    "пт": "Fri", "сб": "Sat", "вс": "Sun",
}
_WEEKDAYS_LONG = {
    "понедельник": "Monday", "вторник": "Tuesday",
    "среда": "Wednesday", "четверг": "Thursday",
    "пятница": "Friday", "суббота": "Saturday",
    "воскресенье": "Sunday",
}
_MONTHS_GEN = {
    "января": "January", "февраля": "February", "марта": "March",
    "апреля": "April", "мая": "May", "июня": "June",
    "июля": "July", "августа": "August", "сентября": "September",
    "октября": "October", "ноября": "November", "декабря": "December",
}
_MONTHS_NOM = {
    "Январь": "January", "Февраль": "February", "Март": "March",
    "Апрель": "April", "Май": "May", "Июнь": "June",
    "Июль": "July", "Август": "August", "Сентябрь": "September",
    "Октябрь": "October", "Ноябрь": "November", "Декабрь": "December",
}
_MONTHS_SHORT_EN = {
    "янв": "Jan", "фев": "Feb", "мар": "Mar", "апр": "Apr",
    "май": "May", "июн": "Jun", "июл": "Jul", "авг": "Aug",
    "сен": "Sep", "окт": "Oct", "ноя": "Nov", "дек": "Dec",
}
_PLURAL_EN = {
    "игра": ("play", "plays"), "игры": ("play", "plays"),
    "игр": ("play", "plays"),
    "карта": ("map", "maps"), "карты": ("map", "maps"),
    "карт": ("map", "maps"),
    "день": ("day", "days"), "дня": ("day", "days"),
    "дней": ("day", "days"),
    "сессия": ("session", "sessions"), "сессии": ("session", "sessions"),
    "сессий": ("session", "sessions"),
    "попытка": ("attempt", "attempts"), "попытки": ("attempt", "attempts"),
    "попыток": ("attempt", "attempts"),
    "фейл": ("fail", "fails"), "фейла": ("fail", "fails"),
    "фейлов": ("fail", "fails"),
    "месяц": ("month", "months"), "месяца": ("month", "months"),
    "месяцев": ("month", "months"),
    "снимок": ("snapshot", "snapshots"), "снимка": ("snapshot", "snapshots"),
    "снимков": ("snapshot", "snapshots"),
    "промах": ("miss", "misses"), "промаха": ("miss", "misses"),
    "промахов": ("miss", "misses"),
    "нота": ("note", "notes"), "ноты": ("note", "notes"),
    "нот": ("note", "notes"),
    "реплей": ("replay", "replays"), "реплея": ("replay", "replays"),
    "реплеев": ("replay", "replays"),
}
_DYNAMIC_REPLACEMENTS = (
    ("Лучшая аккураси: ", "Best accuracy: "),
    ("Средняя аккураси: ", "Average accuracy: "),
    ("Самое длинное комбо: ", "Longest combo: "),
    ("Лучший PP за попытку", "Best PP per attempt"),
    ("Средний UR", "Average UR"),
    ("Аккураси · ≈ OD ", "Accuracy · ≈ OD "),
    ("аккураси при OD ", "accuracy at OD "),
    ("оценка при OD ", "estimate at OD "),
    ("игровых дней", "played days"),
    ("дней в месяце", "days in month"),
    ("Лучший UR: ", "Best UR: "),
    ("Лучший PP: ", "Best PP: "),
    ("Чаще всего: ", "Most played: "),
    ("Сегодня: ", "Today: "),
    ("Сегодня пока нет завершённых игр", "No completed plays today yet"),
    ("Сегодня пока нет записей", "No records today yet"),
    ("% попаданий", "% hits"),
    ("% аккураси", "% accuracy"),
    ("незавершённых", "unfinished"),
    ("незавершённые", "unfinished"),
    ("незавершённая", "unfinished"),
    ("игр: ранк. ", "plays: ranked "),
    ("неранкнутых ", "unranked "),
    ("ранкнутых ", "ranked "),
    ("неранк. ", "unranked "),
    ("попаданий ", "hits "),
    ("лучший PP ", "best PP "),
    ("(страна #", "(country #"),
    ("страна #", "country #"),
    ("обновлено ", "updated "),
    ("акк. ", "acc. "),
    ("ур. ", "lvl. "),
    ("найдено ", "found "),
    ("Посчитать PP (", "Calculate PP ("),
    ("Темп: ", "Tempo: "),
    (" · длина ", " · length "),
    ("деление ", "divisor "),
    ("прохождение ≈ ", "passing ≈ "),
    (" нот/с", " notes/s"),
    ("Моды: ", "Mods: "),
    ("не завершена", "not completed"),
    ("завершена", "completed"),
    ("первый раз ", "first time "),
    ("последний ", "last "),
    ("База данных: ", "Database: "),
    ("Ошибка базы: ", "Database error: "),
    ("Не удалось открыть реплей:", "Failed to open replay:"),
    ("Не удалось открыть файл:", "Failed to open file:"),
    ("Ошибка синхронизации: ", "Synchronization error: "),
    ("Ошибка: ", "Error: "),
    ("Live: ошибка: ", "Live: error: "),
    ("Бэкап создан: ", "Backup created: "),
    ("Загружаю профиль с ", "Loading profile from "),
    ("Загружаю профиль osu!: ", "Loading osu! profile: "),
    ("Не удалось прочитать scores.db: ", "Failed to read scores.db: "),
    ("Не удалось прочитать osu!.db: ", "Failed to read osu!.db: "),
    ("повреждён scores.db: ", "corrupted scores.db: "),
    ("повреждён osu!.db: ", "corrupted osu!.db: "),
    ("Папка osu! не найдена: ", "osu! folder not found: "),
    ("файл обрывается на смещении ", "file ends at offset "),
    (" МБ", " MB"),
    ("Попадания", "Hits"),
    ("аккураси", "accuracy"),
    ("Аккураси", "Accuracy"),
    ("База готова:", "Database ready:"),
    (" · только ", " · only "),
    ("миссов ", "misses "),
    ("игрок не найден", "player not found"),
    ("не указан ник osu!", "osu! nickname is not set"),
    ("не указан ID osu!", "osu! ID is not set"),
)


_HAS_CYRILLIC_RE = re.compile(r"[А-Яа-яЁё]")
_WEEKDAY_SHORT_RE = re.compile(
    r"(\d{2}\.\d{2}\.\d{4}), (пн|вт|ср|чт|пт|сб|вс)\b"
)
_MONTH_GEN_RE = re.compile(
    r"(\d{1,2}) (января|февраля|марта|апреля|мая|июня|июля|августа|"
    r"сентября|октября|ноября|декабря)( \d{4})?"
)
_MONTH_NOM_RE = re.compile(
    r"\b(Январь|Февраль|Март|Апрель|Май|Июнь|Июль|Август|Сентябрь|"
    r"Октябрь|Ноябрь|Декабрь)( \d{4})\b"
)
_MONTH_SHORT_RE = re.compile(
    r"\b(янв|фев|мар|апр|май|июн|июл|авг|сен|окт|ноя|дек)[.\s](\d{2})\b"
)
_WEEKDAY_LONG_RE = re.compile(
    r"\b(понедельник|вторник|среда|четверг|пятница|суббота|воскресенье)\b"
)
_FROM_TIME_RE = re.compile(r"^с (\d{1,2}:\d{2})\b")
_NOUN_RE = re.compile(
    r"(\d[\d\s]*)\s+(игра|игры|игр|карта|карты|карт|день|дня|дней|"
    r"сессия|сессии|сессий|попытка|попытки|попыток|фейл|фейла|фейлов|"
    r"месяц|месяца|месяцев|снимок|снимка|снимков|промах|промаха|"
    r"промахов|нота|ноты|нот|реплей|реплея|реплеев)\b"
)


def _replace_weekday_short(match: re.Match) -> str:
    return f"{match.group(1)}, {_WEEKDAYS_SHORT.get(match.group(2), match.group(2))}"


def _replace_noun(match: re.Match) -> str:
    number = match.group(1).strip()
    one, many = _PLURAL_EN.get(match.group(2), ("", ""))
    try:
        value = int(number.replace(" ", ""))
    except ValueError:
        value = 2
    return f"{number} {one if value == 1 else many}"


@functools.lru_cache(maxsize=4096)
def _dynamic_en_cached(text: str) -> str:
    text = _WEEKDAY_SHORT_RE.sub(_replace_weekday_short, text)
    text = _MONTH_GEN_RE.sub(
        lambda m: f"{m.group(1)} {_MONTHS_GEN.get(m.group(2), m.group(2))}"
                  f"{m.group(3) or ''}",
        text,
    )
    text = _MONTH_NOM_RE.sub(
        lambda m: f"{_MONTHS_NOM.get(m.group(1), m.group(1))}{m.group(2)}",
        text,
    )
    text = _MONTH_SHORT_RE.sub(
        lambda m: f"{_MONTHS_SHORT_EN.get(m.group(1), m.group(1))} {m.group(2)}",
        text,
    )
    text = _WEEKDAY_LONG_RE.sub(
        lambda m: _WEEKDAYS_LONG.get(m.group(1), m.group(1)),
        text,
    )
    text = _FROM_TIME_RE.sub(r"from \1", text)
    text = _NOUN_RE.sub(_replace_noun, text)
    for old, new in _DYNAMIC_REPLACEMENTS:
        if old in text:
            text = text.replace(old, new)
    return text


def _dynamic_en(text: str) -> str:
    if _CURRENT_CODE != "en" or not text or text.isascii():
        return text
    if not _HAS_CYRILLIC_RE.search(text):
        return text
    return _dynamic_en_cached(text)


def language_path(code: str) -> Path:
    code = str(code or "ru").strip() or "ru"
    nested = LANG_DIR / code / f"{code}.json"
    if nested.is_file():
        return nested
    return LANG_DIR / f"{code}.json"


def available_languages() -> List[str]:
    codes = set()
    try:
        for path in LANG_DIR.glob("*.json"):
            codes.add(path.stem)
        for path in LANG_DIR.glob("*/*.json"):
            codes.add(path.parent.name)
    except OSError:
        return []
    return sorted(codes)


def load_language(code: str) -> None:
    global _CURRENT, _REVERSE, _CURRENT_CODE
    code = str(code or "ru").strip() or "ru"
    _CURRENT_CODE = code
    path = language_path(code)
    data: Dict[str, str] = {}
    try:
        with open(path, "r", encoding="utf-8") as handle:
            loaded = json.load(handle)
        if isinstance(loaded, dict):
            data = {
                str(key): str(value)
                for key, value in loaded.items()
                if isinstance(key, str) and isinstance(value, str)
            }
    except (OSError, ValueError):
        data = {}
    _CURRENT = data
    _REVERSE = {}
    for key, value in data.items():
        _REVERSE.setdefault(value, key)
    _dynamic_en_cached.cache_clear()


def tr(text: str) -> str:
    if not isinstance(text, str) or not text:
        return text
    translated = _CURRENT.get(text)
    if translated is not None:
        return translated
    return _dynamic_en(text)


def untr(text: str) -> str:
    """Перевод обратно в русский ключ — для сравнений и логики."""
    if not isinstance(text, str):
        return text
    return _REVERSE.get(text, text)


def install() -> None:
    """Учит стандартные виджеты переводить текст при создании."""
    global _INSTALLED
    if _INSTALLED:
        return
    _INSTALLED = True

    def patch_widget(cls) -> None:
        original = cls.__init__

        def __init__(self, *args, **kwargs):
            if "text" in kwargs:
                kwargs["text"] = tr(kwargs["text"])
            values = kwargs.get("values")
            if isinstance(values, (list, tuple)):
                kwargs["values"] = [tr(value) for value in values]
            original(self, *args, **kwargs)

        cls.__init__ = __init__

    for widget_class in (
        tk.Label, tk.Button, tk.Checkbutton, tk.Radiobutton,
        ttk.Label, ttk.Button, ttk.Checkbutton, ttk.Combobox,
    ):
        patch_widget(widget_class)

    original_heading = ttk.Treeview.heading

    def heading(self, column, *args, **kwargs):
        if "text" in kwargs:
            text = str(kwargs["text"])
            suffix = ""
            for arrow in ("  ▼ ", "  ▲ ", "  ▼", "  ▲"):
                if text.endswith(arrow):
                    suffix = arrow
                    text = text[:-len(arrow)]
                    break
            kwargs["text"] = tr(text) + suffix
        elif len(args) >= 2 and args[0] == "text" and isinstance(args[1], str):
            args = ("text", tr(args[1]), *args[2:])
        return original_heading(self, column, *args, **kwargs)

    ttk.Treeview.heading = heading

    original_insert = ttk.Treeview.insert

    def tree_insert(self, parent, index, iid=None, **kwargs):
        values = kwargs.get("values")
        if isinstance(values, (list, tuple)):
            kwargs["values"] = [
                tr(value) if isinstance(value, str) else value for value in values
            ]
        if "text" in kwargs:
            kwargs["text"] = tr(str(kwargs["text"]))
        return original_insert(self, parent, index, iid, **kwargs)

    ttk.Treeview.insert = tree_insert

    original_item = ttk.Treeview.item

    def tree_item(self, item, option=None, **kwargs):
        values = kwargs.get("values")
        if isinstance(values, (list, tuple)):
            kwargs["values"] = [
                tr(value) if isinstance(value, str) else value for value in values
            ]
        if "text" in kwargs:
            kwargs["text"] = tr(str(kwargs["text"]))
        return original_item(self, item, option, **kwargs)

    ttk.Treeview.item = tree_item

    original_tree_set = ttk.Treeview.set

    def tree_set(self, item, column=None, value=None):
        if isinstance(value, str):
            value = tr(value)
        return original_tree_set(self, item, column, value)

    ttk.Treeview.set = tree_set

    original_add = ttk.Notebook.add

    def notebook_add(self, child, **kwargs):
        if "text" in kwargs:
            kwargs["text"] = tr(kwargs["text"])
        return original_add(self, child, **kwargs)

    ttk.Notebook.add = notebook_add

    original_configure = tk.Widget.configure

    def widget_configure(self, cnf=None, **kwargs):
        if "text" in kwargs:
            kwargs["text"] = tr(kwargs["text"])
        return original_configure(self, cnf, **kwargs)

    tk.Widget.configure = widget_configure
    tk.Widget.config = widget_configure

    original_string_set = tk.StringVar.set

    def string_set(self, value):
        if isinstance(value, str):
            value = tr(value)
        return original_string_set(self, value)

    tk.StringVar.set = string_set

    original_string_init = tk.StringVar.__init__

    def string_init(self, master=None, value=None, name=None):
        if isinstance(value, str):
            value = tr(value)
        original_string_init(self, master, value, name)

    tk.StringVar.__init__ = string_init

    original_text = tk.Canvas.create_text

    def create_text(self, *args, **kwargs):
        if "text" in kwargs:
            kwargs["text"] = tr(kwargs["text"])
        return original_text(self, *args, **kwargs)

    tk.Canvas.create_text = create_text

    original_title = tk.Wm.title

    def title(self, string=None):
        if string is not None:
            string = tr(string)
        return original_title(self, string)

    tk.Wm.title = title

    for name in ("showinfo", "showwarning", "showerror", "askyesno"):
        original = getattr(messagebox, name)

        def make_wrapper(func):
            def wrapper(title=None, message=None, **kwargs):
                if title is not None:
                    title = tr(title)
                if message is not None:
                    message = tr(message)
                return func(title, message, **kwargs)
            return wrapper

        setattr(messagebox, name, make_wrapper(original))
