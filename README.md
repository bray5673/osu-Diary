# osu-Diary
**osu!Diary** (not diarea) - a tool for **osu!stable** that let you summarize all of your scores and plays to investigate everyday personal statistics.

In osu!, your stats are scattered: the website only keeps your top plays, and `scores.db` does not record retries, fails, hit stability (UR), or how a particular day actually went. **osu!Diary** brings everything into one place: it imports your local history from `scores.db`, `osu!.db`, and `.osr` replays, and quietly tracks live attempts while you play (even when minimized to the system tray). Your osu! files are never modified.

## Quick Start

If you are using the prebuilt release:

1. Run **`osu!Diary.exe`** (no `.bat` files or installation needed).
2. On first launch, select your **osu! stable** folder (the one containing `scores.db` and `osu!.db`).
3. Wait a couple of seconds — the app will index your play history and start tracking new sessions automatically.

If you want it running in the background all the time, enable **Minimize to tray** and **Autostart** under **Settings → Tracker & osu!**.


## How the Diary Works

### Daily Log & Sessions
The **By day** tab groups all plays by date and play session. The active session stays pinned at the top alongside a daily **Elo** rating — a local form estimate calculated from completed plays, accuracy, hit rate, UR, and total play volume. Double-clicking a score from today highlights that beatmap in the overall list.

### Attempt Breakdown, Timeline & BPM
For any attempt or beatmap, you can open detailed stats:
- **Miss & combo-break timeline** — see exactly when misses, slider breaks, and early/late 100s/50s happened during the map.
- **BPM & click-speed analyzer** — visualizes BPM changes across the map, required clicks per second (NPS) to pass, and rate toggles (including DT/HT and custom rates).
- **PP calculator** — estimates PP via `rosu-pp` from actual 300/100/50/miss counts and combo, including failed attempts.
- **`.osr` replays** — local replays from `Replays`, `Data\r`, and `Downloads` are merged into your history; the reveal button opens Explorer only when an exact `.osr` match exists on disk.

### Beatmaps, Mods & Play Quality
- **All maps** — full beatmap history with search and filters. All major mods are supported in the mod filter (double-click the **DT** tile to switch **DT → NC**).
- **Quality** — hit rate, accuracy, average UR, and miss causes over a chosen day range or the current month.
- **Summary** — active days, streaks, unique maps, and monthly activity.

### Profile & Servers
The header displays your player card (avatar, banner, country flag, clan/team, rank, PP, accuracy, and top 50 plays). You can connect official **Bancho** in **Settings → Profile & Servers**.

(Profile system on private servers currently in dev, but you can add it)


## Where Data Is Stored

All app data lives next to `osu!Diary.exe` and never touches your osu! installation:

- `config.json` — settings, theme, and connected accounts;
- `play_log.db` — local SQLite database of plays and sessions;
- `logs/play_log.log` — technical log (system specs, tab/window open timings, errors);
- `cache/` — cached avatars, banners, flags, and map covers;
- `backups/` — automatic database backups;
- `themes/` and `lang/` — custom themes and localization files.

To reset everything, close the app and delete the files and folders above.


## Running from Source & Building

Requirements: **Windows 10/11**, **osu! stable**, **Python 3.10+** (only needed when running from source or building).

Run from source:

```powershell
python -m pip install -r requirements.txt
pythonw osu_play_log.pyw
```

Build portable `osu!Diary.exe`:

```powershell
python -m pip install -r requirements.txt pyinstaller
python build_win.py
```

`build_win.py` compiles the native monitor library (`diary_core.c` → `diary_core.dll`), builds `dist/osu!Diary.exe`, prepares a clean `release/osu!Diary/` folder, and packs `release/osu!Diary-win64.zip`.


## Themes, Languages & Privacy

- **Themes**: light, dark, or system theme, built-in presets (`midnight`, `nord`, `sakura`, `amoled`, `gruvbox`), plus custom `.json` themes in `themes/` (see [themes/README.md](themes/README.md)).
- **Languages**: Russian and English interfaces via `lang/`.
- **Privacy**: no telemetry or hidden uploads. Network requests are only used to fetch your profile, avatars/flags, and osu!track stats (when enabled).


## Project Structure

```text
osu_play_log.py      UI and main application logic
playlog_core.py      SQLite storage, osu!.db / scores.db parsers, sync
diary_sync.py        background session monitor for osu! stable
diary_core.c         native C helper library (compiled to diary_core.dll)
osutrack.py          osu! profile and osu!track integration
replay_tools.py      local .osr replay parsing and lookup
pp_calc.py           rosu-pp calculations
beatmap_timing.py    BPM, beat divisor, and NPS analyzer
ui_assets.py         embedded UI assets
i18n.py              localization
build_win.py         Windows release build script
```

## Font License

The UI uses **Comfortaa** under the SIL Open Font License ([fonts/Comfortaa-OFL.txt](fonts/Comfortaa-OFL.txt)).
