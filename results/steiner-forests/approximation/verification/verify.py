"""Local checks for the manuscript bundle. The default does not execute Lean."""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
FORMAL = ROOT / "formal"
PROJECT = "9055a70e5a4fa7f5b2a8413997f81a3a562a44bb391424fc4bb754b5164fec6d"
ROOT_LINES = "acbff95a89dabbcc24500a8c9fa16f5c22cef102025f14eb489d4b5a9dc7c1ea"
EXPORT = "d84fd2e5a2bc12169390cfd58f29d681fef05932f628069f2b4a4f4af0ba5404"
EXPECTED = {"Quot.sound", "propext", "Classical.choice"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def read(name):
    return json.loads((ROOT / name).read_bytes())


def sha(data):
    return hashlib.sha256(data).hexdigest()


def file(name):
    path = ROOT / name
    require(path.resolve() == path and path.is_relative_to(ROOT) and path.is_file(),
            "Missing or indirect bundle member " + name)
    return path.read_bytes()


def check_sources():
    inventory = read("SHA256.json")
    for key, value in inventory.items():
        require(sha(file(key)) == value, "Bundle member changed " + key)
    inputs = read("verification/inputs.json")
    require(len(inputs) == 1230 and all(inventory[n] == x for n, x in inputs.items()), "Incorrect Lean input list")
    require(sha(file("verification/inputs.json")) == PROJECT, "Wrong project")
    lines = "".join(inputs[k] + "  " + k.removeprefix("formal/") + "\n" for k in sorted(inputs))
    require(sha(lines.encode()) == ROOT_LINES, "Wrong input list, order or path")
    cfgs = {"lean-toolchain", "lakefile.lean", "lakefile.toml", "lake-manifest.json"}
    # After a build, dependency source trees are not additional project inputs.
    actual = set()
    for base, subdirs, names in os.walk(FORMAL):
        if Path(base) == FORMAL and ".lake" in subdirs:
            subdirs.remove(".lake")
        require(not any((Path(base) / p).is_symlink() for p in subdirs), "Indirect formal source directory")
        for n in names:
            if n.endswith(".lean") or n in cfgs:
                actual.add((Path(base) / n).relative_to(ROOT).as_posix())
    require(actual == set(inputs), "Unexpected Lean or Lake files")
    replay = read("verification/replay.json")
    require(replay["passed"] and replay["project"] == PROJECT and replay["lines"] == ROOT_LINES, "Replay mismatch")
    require(replay["clean_project_objects_before"] == 0 and
            replay["fresh_project_modules"] == replay["equal_objects"] == 1227, "Object counts")
    for lib in read("formal/lake-manifest.json")["packages"]:
        require(replay["dependencies"][lib["name"]]["manifest_commit"] == lib["rev"], "Dependency revision")
    proof = replay["common_export"]
    require(proof["sha256"] == EXPORT and proof["roots"] == 1264 and
            sum(proof["declaration_records"].values()) == 34837, "Export mismatch")
    require(set(proof["axioms"]) == EXPECTED and all(x["code"] == 0 for x in replay["proof_replay"].values()),
            "Saved kernel checks")
    originals = read("verification/axioms.json")
    references = re.findall(r"^#print axioms (\S+)", file("formal/Candidate.lean").decode(), re.M)
    require(len(references) == len(originals) == 1264 and set(references) == set(originals), "Query inventory")
    require(set().union(*(set(a) for a in originals.values())) == EXPECTED, "Unexpected axioms")
    print("Checked", len(inventory), "files against the local inventory and 1230 inputs against the pinned project")
    more = read("verification/extended.json")
    require(more["status"] == 0 and more["all_results_equal"] and more["log_byte_equal"] and
            more["project"] == PROJECT and more["original_1264_matched"] == len(originals), "Additional replay")
    require(len(set(more["declared"])) == len(more["declared"]) == more["queries"] == 8045 and
            set(originals) <= set(more["declared"]), "Additional query names")
    require(sha(probe(more["declared"])) == more["input_sha256"], "Different supplemental query script")
    return originals


def check_map(originals):
    chart = read("verification/claims.json")
    require(chart["project"] == PROJECT and chart["paper"] == sha(file("paper.tex")) and
            chart["pdf"] == sha(file("paper.pdf")), "Map belongs to a different version")
    source = file("paper.tex").decode().splitlines()
    found = {}
    for i, text in enumerate(source, 1):
        e = re.search(r"\\begin\{(?:main[ABC]|lemma|proposition|claim)\}(?:\[[^]]+\])?\\label\{([^}]+)\}", text)
        if e:
            require(e[1] not in found, "Duplicate manuscript label")
            found[e[1]] = i
    require(len(found) == 20 and found == {r["label"]: r["line"] for r in chart["claims"]},
            "Mismatch between statement map and manuscript")
    checks = dict(originals)
    for row in chart["claims"]:
        require(row["roots"] and row["statement"] and row["resources"], "Missing claim detail")
        for name in row["roots"]:
            ref = chart["roots"][name]
            line = file(ref["file"]).decode().splitlines()[ref["line"] - 1]
            require(re.search(r"\b(?:lemma|theorem)\s+", line) and name.rsplit(".", 1)[-1] in line,
                    "Check source for " + name)
            require(set(ref["axioms"]) <= EXPECTED and checks.setdefault(name, ref["axioms"]) == ref["axioms"],
                    "Root mismatch " + name)
    print("Matched 20 named statements and", len(chart["roots"]), "distinct Lean theorem locations")
    print("This matches pointers. It does not decide whether a formal statement expresses the given mathematics.")
    require(set(checks) <= set(read("verification/extended.json")["declared"]), "Unchecked proof pointer")
    return checks


def rates(negative):
    report = subprocess.check_output([sys.executable, "-BI", str(HERE / "check_rates.py")])
    require(report == file("verification/rates.json"), "Unexpected rate report")
    j = json.loads(report)
    require([j[x] for x in ("raw_blocks", "rectangles", "segments", "endpoints")] == [309, 2256, 3561, 7122],
            "Rate table sizes")
    require(sum(j["checks_by_formula"].values()) == 441442, "Counted comparisons")
    print("Recomputed six response tables with exact fractions. All 7122 endpoint tests passed.")
    if not negative:
        return
    # Only the scratch copy is modified. The final endpoint of an absent-state
    # interval is shortened by a single grid unit, leaving local values unchanged.
    with tempfile.TemporaryDirectory() as scratch:
        base = Path(scratch)
        data = base / "formal/RP/Receipt"
        data.mkdir(parents=True)
        script = base / "verification/check_rates.py"
        script.parent.mkdir()
        shutil.copyfile(HERE / script.name, script)
        for n, expected in j["receipt_data_sha256"].items():
            b = file("formal/RP/Receipt/" + n)
            require(sha(b) == expected, "Incorrect clean table")
            (data / n).write_bytes(b)
        path = data / "Raw04.lean"
        left, right = path.read_text(encoding="utf-8").split("def cell0024 : Tree := ", 1)
        changed = right.replace("⟨sc 2100000000000000,", "⟨sc 2099999999999999,", 1)
        path.write_text(left + "def cell0024 : Tree := " + changed, encoding="utf-8")
        require(sha(path.read_bytes()) == "4cc8b28efb6012ea2c5a38ab2c0791581ae1087e0b6d38a7cbf3f0f2262d7b15",
                "Incorrect negative control")
        run = subprocess.run([sys.executable, "-BI", str(script)], cwd=base, capture_output=True)
        require(run.returncode and b"assert start==one" in run.stderr, "Missed coverage gap")
        print("Rejected the negative control at the required interval-cover test")


def probe(names):
    return ("import Candidate\n" + "".join("#print axioms " + name + "\n" for name in sorted(names))).encode()


def build(checks, fresh, export_dir):
    require((FORMAL / ".lake/packages/mathlib").is_dir(), "Prepare the pinned public dependencies first")
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    env["LEAN_ABORT_ON_PANIC"] = "1"
    subprocess.run(["lake", "--no-cache", "--wfail", "build", "Candidate"], cwd=FORMAL, env=env, check=True)
    more = read("verification/extended.json")
    code = probe(more["declared"])
    out = subprocess.check_output(["lake", "--no-cache", "env", "lean", "--stdin"], cwd=FORMAL,
                                  input=code, env=env).decode()
    observed = {}
    for line in out.splitlines():
        m = re.fullmatch(r"'(.+?)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)", line)
        require(m and m[1] not in observed, "Invalid axiom response " + line)
        observed[m[1]] = sorted(m[2].split(", ")) if m[2] else []
    require(set(observed) == set(more["declared"]) and all(observed[n] == v for n, v in checks.items()),
            "Transitive axioms differ from the recorded answers")
    require(sha((json.dumps(observed, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()) ==
            more["local_dict_sha256"], "Extended axiom inventory mismatch")
    print("Built Candidate and matched", len(observed), "explicit transitive axiom queries")
    if export_dir:
        export_dir = Path(export_dir).resolve()
        export_dir.mkdir(parents=True, exist_ok=False)
        output = export_dir / "signature-export.log"
        names = sorted(read("verification/axioms.json"))
        with output.open("xb") as dest:
            subprocess.run(["lake", "--no-cache", "env", "leanexport", "Candidate", "--", *names],
                           cwd=FORMAL, env=env, stdout=dest, check=True)
        h = hashlib.sha256()
        with output.open("rb") as stream:
            for block in iter(lambda: stream.read(1048576), b""):
                h.update(block)
        require(h.hexdigest() == EXPORT, "Re-export differs from the recorded bytes. Investigate the environment.")
        shutil.copyfile(HERE / "checked.json", export_dir / "checked.json")
        print("Reproduced the recorded export of the 1264 roots and their dependencies")
    if fresh:
        subprocess.run(["lake", "--no-cache", "env", "leanchecker", "--fresh", "--verbose", "Candidate"],
                       cwd=FORMAL, check=True, env=env)
        print("Rechecked imported modules with leanchecker --fresh")


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--rates", action="store_true", help="re-evaluate the complete finite response certificate")
    args.add_argument("--negative", action="store_true", help="also test a damaged copy, implies --rates")
    args.add_argument("--build", action="store_true", help="build with the pinned dependencies and re-check declarations")
    args.add_argument("--fresh", action="store_true", help="also run leanchecker --fresh, implies --build")
    args.add_argument("--export-to", metavar="NEW_DIR", help="also reproduce the archived export, implies --build")
    a = args.parse_args()
    checks = check_map(check_sources())
    if a.rates or a.negative:
        rates(a.negative)
    if a.build or a.fresh or a.export_to:
        build(checks, a.fresh, a.export_to)


if __name__ == "__main__":
    main()
