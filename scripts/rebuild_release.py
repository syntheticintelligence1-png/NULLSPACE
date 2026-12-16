#!/usr/bin/env python3
"""Build all original NULLSPACE kit ZIPs without storing duplicate data in Git.

Usage: python3 scripts/rebuild_release.py /path/to/new-directory [--repo ROOT]
The output directory must not exist. Use a clean checkout. Python 3.10+,
standard library only. ZIP timestamps, modes, order and compression settings
come from release-layout.tsv beside this file. All seven resulting SHA-256
digests must match docs/release-sha256.txt before anything is published.
"""
import argparse
import datetime
import hashlib
from pathlib import Path
import tempfile
import zipfile
import zlib

HERE = Path(__file__).resolve().parent


def layout():
    assets = {}
    for line in (HERE / "release-layout.tsv").read_text(encoding="utf-8").splitlines():
        if not line or line.startswith("#"):
            continue
        if line.startswith("@\t"):
            _, name, base, level, prefix = line.split("\t")
            if Path(name).name != name or not name.endswith(".zip") or name in assets:
                raise ValueError(f"Invalid archive name {name!r}")
            items = []
            assets[name] = (int(level), items)
            continue
        stamp, mode, relative = line.split("\t")
        member = relative if prefix == "-" else f"{prefix}/{relative}"
        source = Path(base) / relative
        for path in (source, Path(member)):
            if path.is_absolute() or ".." in path.parts:
                raise ValueError(f"Unsafe path {path}")
        date = datetime.datetime.strptime(stamp, "%Y%m%dT%H%M%S")
        info = zipfile.ZipInfo(member, date.timetuple()[:6])
        info.create_system = 3
        info.external_attr = (0o100000 | int(mode, 8)) << 16
        items.append((source, info))
    return assets


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new directory for seven ZIPs and SHA256SUMS.txt")
    parser.add_argument("--repo", type=Path, default=HERE.parent, help="NULLSPACE checkout")
    args = parser.parse_args()
    root = args.repo.resolve()
    destination = args.output.resolve()
    if destination.exists():
        parser.error(f"Output already exists: {destination}")
    listing = (root / "docs/release-sha256.txt").read_text(encoding="ascii")
    expected = {n: h for h, n in (line.split() for line in listing.splitlines() if line)}
    archives = layout()
    if len(expected) != 7 or archives.keys() != expected.keys():
        raise SystemExit("Archive names disagree with the seven published checksums")
    destination.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=destination.parent) as staging:
        temp = Path(staging) / "verified"
        temp.mkdir()
        for name, (level, items) in archives.items():
            path = temp / name
            with zipfile.ZipFile(path, "x") as z:
                for source, info in items:
                    data = (root / source).read_bytes()
                    z.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=level)
            actual = digest(path)
            if actual != expected[name]:
                raise SystemExit(
                    f"Mismatch for {name} with zlib {zlib.ZLIB_RUNTIME_VERSION}. "
                    f"Expected {expected[name]}, got {actual}. Check source bytes, "
                    "line endings and zlib version. No assets were installed."
                )
            print(f"{actual}  {name}", flush=True)
        (temp / "SHA256SUMS.txt").write_bytes(listing.encode("ascii"))
        temp.rename(destination)
    print(f"Verified seven release assets in {destination}")


if __name__ == "__main__":
    main()
