"""Assemble or verify a fresh, local Lean tree from the B1 source lock.

Adapted for the public v2 package. The local and external inputs have separate locks.

Usage:
    python3 -BI prepare.py /new/path --oai /pinned/openai-math/lean
    python3 -BI prepare.py /new/path --check

The optional --profile F01 selects the two main algorithms only.
No network reads, dependency resolution, proof commands or file replacements.
Python 3.10 or newer.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
OWN = "8ca0c18f9fde69e90b3c582e20ef364bbdd4e8ce48b4f0bedc7b0f87e3823efa"
PUBLIC = "efefff1da0d46864bc433396ce885aff72c5bf18877829ab25a3d783836b360a"
PATH = re.compile(r"(?:lean-toolchain|lakefile\.toml|lake-manifest\.json|(?:BOne|Word3|OAI)(?:/[A-Za-z0-9_]+)+\.lean)")


def digest(block):
    return sha256(block).hexdigest()


def fail(message):
    raise SystemExit(message)


def read(base, name, expected):
    current = base
    for segment in Path(name).parts:
        current = current / segment
        if current.is_symlink():
            fail("Unexpected symbolic link: " + name)
    if not current.is_file():
        fail("Missing regular file: " + name)
    data = current.read_bytes()
    if digest(data) != expected:
        fail("SHA-256 mismatch: " + name)
    return data


PROFILES = {
    "F01": {
        "exclude": [
            "BOne/GridAccess.lean",
            "BOne/GridAll.lean",
            "BOne/GridArity.lean",
            "BOne/GridLengths.lean",
            "BOne/GridPowers.lean",
            "BOne/GridQuantifiers.lean",
            "BOne/GridReplay.lean",
            "BOne/GridRows.lean",
            "BOne/GridRunStandalone.lean",
            "BOne/GridSource.lean",
            "BOne/GridTape.lean",
            "BOne/GridTheorem.lean",
            "BOne/GridTotal.lean",
            "BOne/ReviewB1.lean",
            "BOne/RightScore.lean",
            "BOne/RoleFlip.lean",
            "BOne/RoleOutput.lean",
            "BOne/ScoredRows.lean",
            "BOne/TwoOrders.lean",
            "BOne/Verification.lean"
        ],
        "lean_modules": 1625,
        "root": "BOne.Replay",
        "sha256": "8543b8b7356bfaa50b64e11ce28d5500e943dff31df9ce87a400256969ec2143"
    },
    "G02": {
        "exclude": [],
        "lean_modules": 1645,
        "root": "BOne.ReviewB1",
        "sha256": "0145c635c1d741d4266d673753d8d93002888da7e8d8c1e22face88c1739f60d"
    }
}


def selection(profile):
    own = json.loads(read(HERE, "inputs.json", OWN))
    upstream = json.loads(read(HERE, "oai.json", PUBLIC))
    if len(own) != 1322 or not all(k.startswith("formal/") for k in own):
        fail("Incorrect project input list")
    public = upstream["files"]
    if len(public) != 326 or not all(k.startswith("OAI/") for k in public):
        fail("Incorrect external input list")
    spec = PROFILES[profile]
    entries = {k.removeprefix("formal/"): v for k, v in own.items()}
    if entries.keys() & public.keys():
        fail("Ambiguous module")
    entries.update(public)
    for k in spec["exclude"]:
        del entries[k]
    if any(not PATH.fullmatch(n) for n in entries):
        fail("Malformed input path")
    if len(entries) != spec["lean_modules"] + 3:
        fail("Wrong number of files")
    serial = "".join(f"{entries[k]}  {k}\n" for k in sorted(entries))
    if digest(serial.encode()) != spec["sha256"]:
        fail("Mismatched input-set identity")
    return entries, spec


def validate(root, entries):
    if not root.is_dir():
        fail("Destination is not a directory")
    for k, v in entries.items():
        read(root, k, v)
    # A separate audit driver belongs outside the staged project.
    found = set()
    for path in root.iterdir():
        if path.name == ".lake":
            continue
        if path.is_symlink():
            fail("Unexpected link: " + path.name)
        if path.is_dir() and path.name not in ("OAI", "Word3", "BOne"):
            fail("Unexpected directory: " + path.name)
        for item in path.rglob("*") if path.is_dir() else (path,):
            if item.is_symlink():
                fail("Unexpected link: " + str(item))
            if not item.is_dir():
                found.add(item.relative_to(root).as_posix())
    if found != set(entries):
        fail("Extra input: " + ", ".join(sorted(found - set(entries))[:3]))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("destination", type=Path)
    cli.add_argument("--profile", choices=["F01", "G02"], default="G02")
    mode = cli.add_mutually_exclusive_group(required=True)
    mode.add_argument("--oai", type=Path, help="the pinned OpenAI Math lean/ directory")
    mode.add_argument("--check", action="store_true", help="rehash an already prepared tree")
    args = cli.parse_args()
    if args.destination.is_symlink():
        fail("Destination must not be a symbolic link")
    root = args.destination.resolve()
    entries, spec = selection(args.profile)
    if not args.check:
        source = args.oai.resolve(strict=True)
        if not source.is_dir() or root.exists() or HERE.parent in root.parents or source in root.parents:
            fail("Use a valid lean/ source and a fresh destination outside both source trees")
        # Check every input before creating any output.
        data = {k: read(source if k.startswith("OAI/") else HERE, k, v)
                for k, v in entries.items()}
        root.mkdir(parents=True, exist_ok=False)
        for name, content in data.items():
            path = root / name
            path.parent.mkdir(exist_ok=True, parents=True)
            with path.open("xb") as out:
                out.write(content)
    validate(root, entries)
    print(f'{args.profile}  {spec["sha256"]}  {len(entries)} files  +{spec["root"]}')


if __name__ == "__main__":
    main()
