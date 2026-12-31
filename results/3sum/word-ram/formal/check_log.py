"""Read a saved Lake build log for one of the two B1 reader profiles.

This is a completeness check for the expected Lean reports. It does not
authenticate a log, replay proof terms, or substitute for a zero exit code.
Requires prepare.py, inputs.json, oai.json and the accompanying source files.
"""
import argparse
import collections
import hashlib
import importlib.util
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
SCRIPT = "8b957d1f3f096d892fff0b47d99f3b0862137215ad5cb0793cfad3f2acd3b85f"
AXIOMS = {"Classical.choice", "propext", "Quot.sound"}
RESPONSE = re.compile(
    r"^info: (?:.*/)?(BOne/[\w/]+\.lean):(\d+):\d+: '(\S+)' "
    r"(?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$")
BUILT = re.compile(r"\]\s+Built ((?:BOne|Word3|OAI)\.[\w.]+)(?:\s|$)")
ANSI = re.compile(r"\x1b\[[0-9;]*[a-zA-Z]")


def fail(message):
    raise SystemExit(message)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("log", type=Path)
    cli.add_argument("--profile", default="G02", choices=["F01", "G02"])
    cli.add_argument("--cold", action="store_true", help="also require a fresh build of every local module")
    args = cli.parse_args()
    helper = ROOT / "prepare.py"
    if hashlib.sha256(helper.read_bytes()).hexdigest() != SCRIPT:
        fail("Wrong preparation tool")
    spec = importlib.util.spec_from_file_location("b1_local_source", helper)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    entries, profile = module.selection(args.profile)
    expected = collections.Counter()
    requested = set()
    for path, digest in entries.items():
        if path.endswith(".lean"):
            requested.add(path[:-5].replace("/", "."))
        if not path.startswith("BOne/"):
            continue
        data = module.read(ROOT, path, digest)
        for line_no, line in enumerate(data.decode().splitlines(), 1):
            if line.startswith("#print axioms "):
                expected[path, line_no, line.removeprefix("#print axioms ").strip()] += 1
    seen = collections.Counter()
    reports = {}
    built = set()
    warnings = []
    log = args.log.read_bytes()
    lines = ANSI.sub("", log.decode()).splitlines()
    for line in lines:
        if "sorryAx" in line or line.startswith(("error:", "warning: BOne/")):
            fail("Rejected diagnostic: " + line[:200])
        if line.startswith("warning:"):
            warnings.append(line)
        hit = BUILT.search(line)
        if hit:
            if hit[1] in built:
                fail("Duplicate build entry: " + hit[1])
            built.add(hit[1])
        hit = RESPONSE.match(line)
        if hit is None:
            if "depends on axioms:" in line or "does not depend on any axioms" in line:
                fail("Unexpected axiom report: " + line[:200])
            continue
        path, number, name, raw = hit.groups()
        seen[path, int(number), name] += 1
        values = {v.strip() for v in (raw or "").split(",") if v.strip()}
        if not values.issubset(AXIOMS):
            fail("Unapproved axioms for " + name + ": " + repr(sorted(values)))
        if name in reports and reports[name] != values:
            fail("Inconsistent axiom reports for " + name)
        reports[name] = values
    if not lines or not re.fullmatch(r"Build completed successfully \(\d+ jobs?\)\.", lines[-1]):
        fail("Missing successful Lake ending")
    if expected != seen:
        fail(f"Report inventory mismatch. Missing {list(expected-seen)[:4]}. Extra {list(seen-expected)[:4]}.")
    if args.cold and built != requested:
        fail(f"Cold build mismatch. Missing {len(requested-built)}. Extra {len(built-requested)}.")
    print(args.profile, profile["root"], profile["sha256"])
    print("Log SHA-256", hashlib.sha256(log).hexdigest())
    print("Local modules built in this log", len(built), "of", len(requested))
    print("Queries", sum(seen.values()), "distinct", len(reports), "empty", sum(not s for s in reports.values()))
    print("Axioms used", sorted(set().union(*reports.values())))
    for line in warnings:
        print(line)


if __name__ == "__main__":
    main()
