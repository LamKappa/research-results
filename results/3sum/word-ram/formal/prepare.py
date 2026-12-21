"""Prepare an isolated replay of the pinned Word RAM proof.

Only the source text enumerated in the two manifests enters the new
directory. No package configuration or proof code is run by this tool.
Use Python 3.10 or later. See README.md for Lake commands.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
from pathlib import Path
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parent
PIN = "d8a83e95f2784780115951f4e26343f0de305676"
RAW = "https://raw.githubusercontent.com/openai/math/" + PIN + "/lean/"


def encode(value):
    return (json.dumps(value, sort_keys=True, indent=2, ensure_ascii=False) + "\n").encode()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check(data, expected, label):
    if digest(data) != expected:
        raise SystemExit("SHA-256 mismatch for " + label)
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path, help="new, separate working directory")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--from-source", type=Path, help="the lean/ folder of the pinned checkout")
    group.add_argument("--fetch", action="store_true", help="read pinned source files over HTTPS")
    parser.add_argument("--expect-lean", help="expected hash of the Lean and Lake inputs")
    args = parser.parse_args()
    dest = args.destination.resolve()
    if dest.exists() or ROOT in dest.parents:
        raise SystemExit("Use a fresh path outside the source directory.")
    own = json.loads((ROOT / "inputs.json").read_text(encoding="utf-8"))
    oai = json.loads(check((ROOT / "oai.json").read_bytes(),
                           "8d41683aa0bb01f6434d1a55c7f5e3936240fc79873bfed64a49076dfaac865f",
                           "oai.json"))
    fingerprint = digest(encode(own))
    if args.expect_lean and args.expect_lean != fingerprint:
        raise SystemExit("Wrong proof input fingerprint.")
    if oai["revision"] != PIN or oai["url_prefix"] != RAW or len(oai["files"]) != 251:
        raise SystemExit("Wrong upstream pin or inventory.")
    files = {}
    for key, sha in own.items():
        if not re.fullmatch(r"formal/(?:lean-toolchain|lakefile\.toml|lake-manifest\.json|Word3(?:/[A-Za-z0-9_]+)?\.lean)", key):
            raise SystemExit("Unexpected input name " + key)
        name = key.removeprefix("formal/")
        files[name] = check((ROOT / name).read_bytes(), sha, key)
    for name, sha in oai["files"].items():
        if not re.fullmatch(r"OAI/(?:[A-Za-z0-9_]+/)*[A-Za-z0-9_]+\.lean", name):
            raise SystemExit("Unexpected external input name " + name)
        if args.from_source:
            data = (args.from_source / name).read_bytes()
        else:
            with urlopen(RAW + name, timeout=60) as response:
                data = response.read()
        files[name] = check(data, sha, name)
    dest.mkdir(parents=True, exist_ok=False)
    for name, data in files.items():
        path = dest / name
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as output:
            output.write(data)
        check(path.read_bytes(), digest(data), name)
    print("Lean and Lake inputs", fingerprint)
    print("External source", PIN, len(oai["files"]), "modules")
    print("Prepared", len(files), "files")


if __name__ == "__main__":
    main()
