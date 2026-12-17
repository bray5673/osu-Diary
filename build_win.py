"""Сборка переносимого osu!Diary.exe (Windows, PyInstaller one-file)."""

from __future__ import annotations

import shutil
import subprocess
import sys
import zipfile
from pathlib import Path

from PIL import Image

ROOT = Path(__file__).resolve().parent
DIST = ROOT / "dist"
BUILD = ROOT / "build"
RELEASE = ROOT / "release"
APP_NAME = "osu!Diary"
EXE = DIST / f"{APP_NAME}.exe"
ICON_PNG = ROOT / "app_icon.png"
ICON_ICO = ROOT / "app_icon.ico"
NATIVE_C = ROOT / "diary_core.c"
NATIVE_DLL = ROOT / "diary_core.dll"


def _find_vcvars64() -> Path | None:
    vswhere = Path(
        r"C:\Program Files (x86)\Microsoft Visual Studio\Installer\vswhere.exe"
    )
    if vswhere.is_file():
        try:
            proc = subprocess.run(
                [
                    str(vswhere), "-latest", "-products", "*",
                    "-requires", "Microsoft.VisualStudio.Component.VC.Tools.x86.x64",
                    "-property", "installationPath",
                ],
                capture_output=True, text=True, check=False,
            )
            install = proc.stdout.strip()
            if install:
                cand = Path(install) / "VC" / "Auxiliary" / "Build" / "vcvars64.bat"
                if cand.is_file():
                    return cand
        except OSError:
            pass
    for edition in ("Community", "Professional", "Enterprise", "BuildTools"):
        cand = (
            Path(r"C:\Program Files\Microsoft Visual Studio\2022")
            / edition / "VC" / "Auxiliary" / "Build" / "vcvars64.bat"
        )
        if cand.is_file():
            return cand
    return None


def build_native_dll() -> None:
    if not NATIVE_C.is_file():
        return
    if (
        NATIVE_DLL.is_file()
        and NATIVE_DLL.stat().st_mtime >= NATIVE_C.stat().st_mtime
    ):
        print(f"Native DLL up to date: {NATIVE_DLL}")
        return
    vcvars = _find_vcvars64()
    if vcvars is not None:
        cmd = (
            f'call "{vcvars}" >nul && '
            f'cl /nologo /O2 /MT /W4 /LD "{NATIVE_C.name}" '
            f'/Fe:"{NATIVE_DLL.name}" kernel32.lib user32.lib psapi.lib '
            f'/link /OPT:REF /OPT:ICF'
        )
        subprocess.run(cmd, cwd=ROOT, check=True, shell=True)
        for ext in (".obj", ".exp", ".lib"):
            junk = ROOT / f"{NATIVE_C.stem}{ext}"
            if junk.is_file():
                try:
                    junk.unlink()
                except OSError:
                    pass
        print(f"Built native DLL (MSVC): {NATIVE_DLL}")
        return
    gcc = shutil.which("gcc")
    if gcc:
        subprocess.run(
            [
                gcc, "-O3", "-shared", "-Wall",
                "-o", str(NATIVE_DLL), str(NATIVE_C),
                "-lkernel32", "-luser32", "-lpsapi",
            ],
            cwd=ROOT, check=True,
        )
        print(f"Built native DLL (GCC): {NATIVE_DLL}")
        return
    if not NATIVE_DLL.is_file():
        print("Warning: no C compiler found; building with Python memory fallback")


def make_icon() -> None:
    image = Image.open(ICON_PNG).convert("RGBA")
    bbox = image.getbbox()
    if bbox:
        image = image.crop(bbox)
    image.save(
        ICON_ICO,
        sizes=[(16, 16), (24, 24), (32, 32), (48, 48), (64, 64),
               (128, 128), (256, 256)],
    )


def clean() -> None:
    for path in (BUILD, DIST, RELEASE):
        if path.exists():
            shutil.rmtree(path)


def build() -> None:
    make_icon()
    build_native_dll()
    command = [
        sys.executable, "-m", "PyInstaller",
        "--noconfirm",
        "--clean",
        "--onefile",
        "--windowed",
        "--name", APP_NAME,
        "--icon", str(ICON_ICO),
        "--add-data", f"{ROOT / 'lang'}{';'}lang",
        "--add-data", f"{ROOT / 'fonts'}{';'}fonts",
        "--add-data", f"{ROOT / 'themes'}{';'}themes",
        "--add-data", f"{ROOT / 'images'}{';'}images",
        "--add-data", f"{ICON_PNG}{';'}.",
    ]
    if NATIVE_DLL.is_file():
        command.extend(["--add-binary", f"{NATIVE_DLL}{';'}."])
    command.extend([
        "--hidden-import", "pystray._win32",
        "--hidden-import", "pystray._util",
        "--exclude-module", "tkinter.test",
        str(ROOT / "osu_play_log.pyw"),
    ])
    subprocess.run(command, cwd=ROOT, check=True)


def make_release() -> None:
    target = RELEASE / APP_NAME
    target.mkdir(parents=True, exist_ok=True)
    shutil.copy2(EXE, target / f"{APP_NAME}.exe")
    for name in ("README.md", "README.ru.md", "config.example.json", "requirements.txt"):
        source = ROOT / name
        if source.is_file():
            shutil.copy2(source, target / name)
    licenses = target / "licenses"
    licenses.mkdir(exist_ok=True)
    for name in ("Comfortaa-OFL.txt",):
        source = ROOT / "fonts" / name
        if source.is_file():
            shutil.copy2(source, licenses / name)
    themes_source = ROOT / "themes"
    if themes_source.is_dir():
        shutil.copytree(
            themes_source, target / "themes", dirs_exist_ok=True
        )
    images_source = ROOT / "images"
    if images_source.is_dir():
        shutil.copytree(
            images_source, target / "images", dirs_exist_ok=True
        )

    archive = RELEASE / f"{APP_NAME}-win64"
    with zipfile.ZipFile(
        archive.with_suffix(".zip"), "w", zipfile.ZIP_DEFLATED
    ) as zf:
        for path in sorted(target.rglob("*")):
            if path.is_file():
                zf.write(path, path.relative_to(RELEASE))


def main() -> int:
    if not ICON_PNG.is_file():
        print("app_icon.png not found")
        return 1
    clean()
    build()
    if not EXE.is_file():
        print("build failed")
        return 1
    make_release()
    try:
        shutil.copy2(EXE, ROOT / f"{APP_NAME}.exe")
    except PermissionError:
        print(
            "Root exe is in use. Close osu!Diary and copy "
            f"{EXE} to {ROOT / (APP_NAME + '.exe')} manually."
        )
    size = EXE.stat().st_size / 1024 / 1024
    print(f"Done: {EXE} ({size:.1f} MB)")
    print(f"Release: {RELEASE / APP_NAME}")
    print(f"Archive: {RELEASE / (APP_NAME + '-win64.zip')}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
