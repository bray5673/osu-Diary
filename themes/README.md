# osu!Track themes

Each `*.json` file in this folder is a theme.

```json
{
  "name": "My theme",
  "dark": true,
  "colors": {
    "BG": "#14141a",
    "CARD": "#1e1e27",
    "TEXT": "#ececf4",
    "PINK": "#ff66aa"
  }
}
```

- `name` is shown in Settings → Appearance → Theme.
- `dark` selects the base palette (`true` = dark, `false` = light).
- `colors` overrides any palette keys from the base theme. Colors must be
  `#RRGGBB`.
- The file name (without `.json`) is the internal theme id. Do not use
  `light`, `dark` or `system`.

Built-in themes: `midnight`, `nord`, `sakura`, `amoled`, `gruvbox`.
User themes can be placed in this folder next to `osu!Track.exe`; they
override built-in themes with the same id.
