"""Verify the fixed source inventory and, with --lean, query the live kernel."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / "formal"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(condition, message):
    if not condition:
        raise SystemExit(message)


def read(name):
    p = ROOT / name
    check(p.is_file() and p.resolve() == p and p.is_relative_to(ROOT), "Bad path " + name)
    return p.read_bytes()


def data(name):
    return json.loads(read(name))


def sha(b):
    return hashlib.sha256(b).hexdigest()


def hash_inputs():
    inventory = data("SHA256.json")
    for name, digest in inventory.items():
        check(sha(read(name)) == digest, "Different bytes in " + name)
    files = data("verification/inputs.json")
    actual = {p.relative_to(ROOT).as_posix() for p in FORMAL.rglob("*")
              if ".lake" not in p.parts and "ThirdParty" not in p.parts
              and (p.suffix == ".lean" or p.name in
                   {"lakefile.toml", "lakefile.lean", "lean-toolchain", "lake-manifest.json"})}
    check(set(files) == actual, "Formal input list changed")
    check(all(inventory.get(k) == v for k, v in files.items()), "Input digests differ")
    canonical = (json.dumps(files, sort_keys=True, indent=2, ensure_ascii=False) + "\n").encode()
    check(canonical == read("verification/inputs.json"), "Noncanonical inventory")
    lines = "".join(files[p] + "  " + p[7:] + "\n" for p in sorted(files))
    replay = data("verification/replay.json")
    check(replay["project"] == sha(canonical), "Project identifier differs")
    check(replay["lines"] == sha(lines.encode()), "Portable project identifier differs")
    check(replay["passed"] and replay["clean_project_objects_before"] == 0,
          "No clean project run recorded")
    check(replay["modules"] == sum(n.endswith(".lean") for n in files), "Inconsistent module count")
    pins = {p["name"]: p["rev"] for p in data("formal/lake-manifest.json")["packages"]}
    check(pins == replay["pins"], "Manifest differs from the rebuild record")
    print("Matched", len(files), "Lean and configuration inputs", replay["project"])
    print("Checked", len(inventory), "archived files")
    return replay


def references(replay):
    claims = data("verification/claims.json")
    declarations = data("verification/declarations.json")
    queries = re.findall(r"^#print axioms (\S+)", read("formal/Candidate.lean").decode(), re.M)
    ax = data("verification/axioms.json")
    check(set(queries) == set(ax) == set(declarations) and len(queries) == len(ax),
          "Query and location indices differ")
    check(all(set(a) <= ALLOWED for a in ax.values()), "Unexpected axiom")
    check(sha(read("verification/axioms.json")) == replay["axioms"], "Axiom digest differs")
    for k, p in (("source", "paper.tex"), ("pdf", "paper.pdf"), ("inputs", "verification/inputs.json")):
        check(claims[k] == sha(read(p)), "Claim table points to a different " + p)
    for name, loc in declarations.items():
        line = read(loc["source"]).decode().splitlines()[loc["line"] - 1]
        decl_match = re.search(r"\b(?:lemma|theorem)\s+([^\s(:{]+)", line)
        check(decl_match and (name == decl_match[1] or name.endswith("." + decl_match[1])), "Check " + name)
    labels = set()
    tex = read("paper.tex").decode().splitlines()
    for c in claims["claims"]:
        label = c["label"]
        check(label not in labels and "\\label{" + label + "}" in tex[c["line"] - 1], label)
        labels.add(label)
        check(c["roots"] and all(k in declarations for k in c["roots"]), "Declaration absent " + label)
    count = len(re.findall(r"\\begin\{(?:main[A-D]|lemma)\}", "\n".join(tex)))
    check(len(labels) == count == 11 and len(queries) == 296, "Unexpected coverage count")
    print("Matched", count, "numbered items and", len(queries), "declaration locations")
    return ax


def live(ax):
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    subprocess.run(["lake", "--no-cache", "--wfail", "build", "Candidate"],
                   cwd=FORMAL, env=env, check=True)
    text = subprocess.run(["lake", "--no-cache", "env", "lean", "Candidate.lean"],
                          cwd=FORMAL, env=env, check=True, capture_output=True, text=True).stdout
    got = {}
    for name, names in re.findall(
            r"'([^\n]+?)' (?:depends on axioms: \[([^\]\n]*)\]|does not depend on any axioms)", text):
        check(name not in got, "Duplicate query " + name)
        got[name] = sorted(names.split(", ")) if names else []
    check(got == ax, "Live axiom report differs")
    print("Compared all live axiom responses")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="run Lake and Lean in formal/")
    args = parser.parse_args()
    saved = references(hash_inputs())
    if args.lean:
        live(saved)
        hash_inputs()
    else:
        print("Archive check only. Use --lean to recheck the formal sources.")
