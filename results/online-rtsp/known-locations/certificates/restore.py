#!/usr/bin/env python3
"""Restore or verify the pinned 3,442 inputs for the known-locations theorem.

Python 3.11 or later. Use 'python3 -I -B certificates/restore.py build DEST'.
The normal mode compiles a small local integer kernel with cc. --python
does the same arithmetic with Python integers, without a C compiler.
No data download, Lean cache or certificate-search procedure is used.
"""

import argparse
import hashlib
import json
import re
import shutil
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parent / "formal"
CONFIG = {"lean-toolchain", "lakefile.toml", "lake-manifest.json"}
SOURCES_SHA = "9fdef4f33bd70e9f53659d5ab056512c2aa376169c2f2e488a7e6c39121c3f6f"
EXPANDED = "2ccc427df3de8a3617055c1725dc29ca81689dc81fdc1d49a90564ecc0bf7640"
IMPORTS = "b7ada0e087f6520c3cb6c2fc45d3a5a2ae7053640f172079fbd7e449b1f5f349"
COMPACT = "33ecf3546b16f4d5959c94104888de5a105efbc842e6fa9fe20ff01da96cd754"
GENERATED = re.compile(
    r"Candidate/(?:RealD[0-9]{2}x[0-9]{3}|CatalogD[0-9]{3}|FormsD[0-9]{3})\.lean"
)
INPUT_BYTES = 1097809340
SUPPORT = {
    "formulas.py": "72f5c5125247b4df365a2e8da21ced3ac3fdefb4acf931911e365202ffd3a076",
    "tables.py": "46f18b0817fbc86e1cd5e5e11a67ce2b9f1b0a826fa65cfe0818ff2c6a74c533",
    "records.py": "7d5a9d018eb0d1c97d1bed08b5b86aefd9e08cdca918af4b9dbdad4cdf95330e",
    "decisions.py": "26377be38048ead44b1ef188f32a14ebde1ec070e4e6b2b003f7552b1a8a2949",
    "compile_rows.py": "cb6b3295e13d4e7b9bdfc78716695334643b15ab6c9a736356547b3275f68e25",
    "splits.tsv": "5c26fc8f3ee357c3ad92f4cc9859192454c294073f5e1a97246b30ca1d3decdd",
    "dot16.c": "ff519eb72938cfae97be43d407d2267e8bb1a05b6d89213fcf8f0c59dd9c8f32",
}


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def sha(x):
    return hashlib.sha256(x).hexdigest()


def canonical(x):
    return sha(
        json.dumps(
            x, sort_keys=True, ensure_ascii=False, separators=(",", ":")
        ).encode()
    )


def hosted_identity(d):
    named = {"formal/" + k: v for k, v in d.items()}
    return sha(
        (
            json.dumps(
                named, sort_keys=True, indent=2, ensure_ascii=False, allow_nan=False
            )
            + "\n"
        ).encode()
    )


def inputs():
    p = HERE / "sources.json"
    require(not p.is_symlink() and p.is_file(), "manifest is not a regular file")
    b = p.read_bytes()
    require(sha(b) == SOURCES_SHA, "invalid expanded manifest")
    files = json.loads(b)
    require(
        len(files) == 3442 and canonical(files) == EXPANDED, "wrong expanded identity"
    )
    for name in files:
        require(
            name in CONFIG
            or name == "Candidate.lean"
            or re.fullmatch(r"Candidate/[A-Za-z0-9_]+\.lean", name),
            "unexpected input name",
        )
    return files


def support_check():
    allowed = set(SUPPORT) | {
        "restore.py",
        "sources.json",
        "README.md",
        "test_restore.py",
    }
    for extra in HERE.iterdir():
        require(
            extra.is_file() and not extra.is_symlink() and extra.name in allowed,
            "unexpected generator file " + extra.name,
        )
    for name, digest in SUPPORT.items():
        p = HERE / name
        require(
            p.is_file() and not p.is_symlink() and sha(p.read_bytes()) == digest,
            "changed generator input " + name,
        )


def enumerate_files(folder):
    require(
        not folder.is_symlink() and folder.is_dir(), "expected an ordinary directory"
    )
    files = set()
    for item in folder.rglob("*"):
        rel = item.relative_to(folder).as_posix()
        require(not item.is_symlink(), "unexpected link " + rel)
        if item.is_dir():
            require(rel == "Candidate", "unexpected directory " + rel)
        else:
            require(item.is_file(), "unexpected object " + rel)
            files.add(rel)
    return files


def inspect_tree(folder, files, compact):
    names = enumerate_files(folder)
    expected = (
        {k for k in files if not GENERATED.fullmatch(k)} if compact else set(files)
    )
    if names != expected:
        raise ValueError(
            "missing="
            + str(sorted(expected - names)[:4])
            + " extra="
            + str(sorted(names - expected)[:4])
        )
    results = {}
    graph = {}
    size = 0
    pattern = re.compile(rb"(?m)^import[ \t]+([A-Za-z0-9_.]+)[ \t]*$")
    for name in sorted(names):
        b = (folder / name).read_bytes()
        h = sha(b)
        require(h == files[name], "input digest mismatch: " + name)
        results[name] = h
        size += len(b)
        graph[name] = [x.decode("ascii") for x in pattern.findall(b)]
    require(
        (folder / "lean-toolchain").read_bytes().strip() == b"leanprover/lean4:v4.35.0",
        "toolchain change",
    )
    require(
        not json.loads((folder / "lake-manifest.json").read_bytes())["packages"],
        "external packages",
    )
    if compact:
        require(
            len(names) == 2062 and hosted_identity(results) == COMPACT,
            "compact input identity",
        )
        print(f"Compact source: {len(names)} inputs, {size} bytes, {COMPACT}")
        return
    require(
        size == INPUT_BYTES and canonical(results) == EXPANDED,
        "expanded input identity",
    )
    require(
        graph["Candidate.lean"] == ["Candidate.SealD"] and canonical(graph) == IMPORTS,
        "import graph mismatch",
    )
    seen = set()
    active = set()

    def visit(name):
        require(
            name in graph and name not in active, "unknown or cyclic import: " + name
        )
        if name in seen:
            return
        active.add(name)
        for dep in graph[name]:
            if dep != "Std":
                require(dep.startswith("Candidate."), "foreign import " + dep)
                visit(dep.replace(".", "/") + ".lean")
        active.remove(name)
        seen.add(name)

    visit("Candidate.lean")
    require(
        seen == names - CONFIG and sum(map(len, graph.values())) == 51964,
        "incomplete closure",
    )
    print(f"Expanded source: {len(names)} inputs, {size} bytes, {EXPANDED}")
    print(
        f"Import graph: {len(seen)} Lean modules, 51964 direct import statements, {IMPORTS}"
    )


def rebuild(dest, files, plain):
    require(sys.version_info >= (3, 11), "Python 3.11 or later required")
    require(__debug__, "run without Python optimization")
    require(not dest.exists() and not dest.is_symlink(), "destination already exists")
    require(dest.parent.is_dir(), "missing parent of destination")
    require(
        not dest.resolve().is_relative_to(FORMAL.resolve()),
        "select a separate output directory",
    )
    support_check()
    inspect_tree(FORMAL, files, True)
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(HERE))
    import compile_rows as compiler

    with TemporaryDirectory(prefix=".expand-", dir=dest.parent) as temp:
        work = Path(temp) / "proof"
        (work / "Candidate").mkdir(parents=True)
        for k in files:
            if not GENERATED.fullmatch(k):
                shutil.copyfile(FORMAL / k, work / k)
        emitted = set()

        def write(label, body):
            k = f"Candidate/{label}.lean"
            require(
                GENERATED.fullmatch(k) and k in files and k not in emitted,
                "invalid generated name " + k,
            )
            b = body.encode("utf-8")
            require(sha(b) == files[k], "generator disagreement: " + k)
            with (work / k).open("xb") as f:
                f.write(b)
            emitted.add(k)
            if len(emitted) % 100 == 0:
                print("Generated", len(emitted), "of 1380", flush=True)

        compiler.generate(work / "Candidate", write, plain)
        require(len(emitted) == 1380, "wrong module count")
        support_check()
        inspect_tree(work, files, False)
        require(not dest.exists() and not dest.is_symlink(), "destination changed")
        work.rename(dest)
    print(
        "Sources restored. To check the proofs, build +Candidate in the new directory."
    )


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    sub = cli.add_subparsers(dest="command", required=True)
    build = sub.add_parser("build", help="create and check a new clean source tree")
    build.add_argument("directory", type=Path)
    build.add_argument(
        "--python",
        action="store_true",
        help="use Python integers for the large dot products",
    )
    verify = sub.add_parser(
        "check", help="check an expanded tree before any Lake build"
    )
    verify.add_argument("directory", type=Path)
    sub.add_parser("inputs", help="verify only the compact input files")
    args = cli.parse_args()
    files = inputs()
    if args.command == "build":
        rebuild(args.directory, files, args.python)
    elif args.command == "check":
        inspect_tree(args.directory, files, False)
    else:
        support_check()
        inspect_tree(FORMAL, files, True)


if __name__ == "__main__":
    main()
