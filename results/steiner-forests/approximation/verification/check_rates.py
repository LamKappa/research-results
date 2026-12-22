"""Recompute numerical evidence and every table input to the formal proof.

Run with --negative to exercise the arithmetic and parser on damaged copies.
Inputs are read without modification. No optimizer is used.
"""

from __future__ import annotations

import argparse
import json
import runpy
import subprocess
import sys
from ast import literal_eval
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
RATES = HERE / "rates"
FORMAL = HERE.parent / "formal" / "RP" / "SF167"
CONFIG = RATES / "config.json"
TREE = RATES / "tree.tsv"


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def run(name, *args):
    cmd = [sys.executable, "-BI", str(RATES / (name + ".py")), *map(str, args)]
    return subprocess.check_output(cmd, text=True, encoding="utf-8")


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def regenerated(temp):
    new = temp / "numbers"
    result = run("emit", new)
    require("376 parts 4811 leaves" in result, "Unexpected table shape")
    names = {"PriceTable.lean", "Vertices.lean"} | {f"PricePart{i:03}.lean" for i in range(376)}
    require({p.name for p in new.iterdir()} == names, "Regeneration incomplete")
    hashes = {}
    for name in sorted(names):
        p = new / name
        require(p.read_bytes() == (FORMAL / name).read_bytes(), "Mismatch in " + name)
        hashes[name] = digest(p)
    return hashes


def positive(temp):
    generated = regenerated(temp)
    eng = run("engine")
    public = run("quote")
    descent = run("descent")
    direct = run("independent/direct")
    raw = temp / "direct.txt"
    raw.write_text(direct, encoding="utf-8")
    slopes = run("independent/slopes", raw)
    entry = run("independent/entry")
    gap = run("independent/gap")
    require(
        "PASS 167835000000 / 100000000000" in eng and "1137189 tests" in eng,
        "Unexpected price verdict",
    )
    require(
        "leaves [697, 4108, 2, 1, 1, 2] depth [11, 35, 1, 0, 0, 1]" in public,
        "Unexpected trees",
    )
    require("PASS public prices" in public, "Public prices")
    require(
        "PASS tree identity" in entry and "total 61938 invalid rejected 11" in entry,
        "Different replies",
    )
    require("PASS 13391968 unmerged affine checks" in slopes, "Incomplete expansion")
    require(
        "PASS exact arithmetic" in gap and "PASS arithmetic only" in descent,
        "Descent constants",
    )
    for x in (
        "34404638728046247189885449",
        "113190483010542/211644244534375",
        "782328455096660600380189333469354933/211644242417932554656250000000000000000000",
    ):
        require(x in gap and x in descent, "Different descent constants")
    comparisons = {}
    for record in direct.splitlines()[5:]:
        tag, n, z, minimum, location = record.split(maxsplit=4)
        require(
            tag not in comparisons and Fraction(minimum) >= 0, "Incorrect minimum for " + tag
        )
        comparisons[tag] = {
            "count": int(n),
            "tight": int(z),
            "minimum": minimum,
            "location": list(literal_eval(location)),
        }
    total = sum(x["count"] for x in comparisons.values())
    zero = sum(x["tight"] for x in comparisons.values())
    require((total, zero) == (4885148, 1111), "Incomplete formula checks")
    require(comparisons["45Z-kink"]["count"] == 70, "Missing interior prices")
    require("24049" in direct and "4108" in direct, "Missing states")
    for line in slopes.splitlines()[:8]:
        tag, n, _, _, minimum = line.split()
        require(
            int(n) == 1673996 and comparisons[tag]["minimum"] == minimum, "Inconsistent slopes"
        )
    return dict(
        config_sha256=digest(CONFIG),
        stream_sha256=digest(TREE),
        unnumbered_sha256=sha256(
            b"".join(row.split(b"\t")[1] + b"\n" for row in TREE.read_bytes().splitlines())
        ).hexdigest(),
        generated_lean=generated,
        leaves=[697, 4108, 2, 1, 1, 2],
        depth=[11, 35, 1, 0, 0, 1],
        aggregate_inequalities=1137189,
        direct=comparisons,
        total=total,
        tight=zero,
        states=24049,
        unmerged=13391968,
        lookup=entry.splitlines(),
        arithmetic=gap.splitlines(),
        integer_tests=eng.strip(),
    )


def damage(scratch):
    # Use the arithmetic engine directly. A hash mismatch alone gives no evidence
    # about detection of a malformed or mathematically incorrect leaf.
    api = runpy.run_path(str(RATES / "engine.py"))
    lines = list(api["stream"](TREE))
    require(len(lines) == 9616 and lines[7].startswith("["), "Controls need the stated stream")
    results = {}

    def reject(which, stream, exception, detail):
        path = scratch / (which + ".tsv")
        path.write_bytes(
            "".join(
                f"{1 if which == 'repeated_id' and i == 2 else i}\t{v}\n"
                for i, v in enumerate(stream, 1)
            ).encode("ascii")
        )
        try:
            api["verify"](CONFIG, path)
        except exception as exc:
            require(detail in str(exc), "Unexpected rejection for " + which)
            results[which] = {
                "exception": exception.__name__,
                "test": detail,
                "stream_sha256": digest(path),
                "unnumbered_sha256": sha256(
                    ("\n".join(stream) + "\n").encode("ascii")
                ).hexdigest(),
            }
            return
        raise ValueError("Accepted damaged data in " + which)

    reject("repeated_id", lines, AssertionError, "node ID")
    reject("incomplete", lines[:-1], AssertionError, "missing child")
    reject("extra", lines + [lines[-1]], AssertionError, "trailing data")
    reject("extra_null", lines + ["null", "junk"], AssertionError, "invalid leaf record")
    for name in ("mixture", "duration", "income", "unused", "float", "boolean"):
        row = json.loads(lines[7])
        exc = AssertionError
        if name == "mixture":
            row[2][0][0][1] -= 1
            detail = "mixture mass"
        elif name == "duration":
            row[1][5] = 10**11
            detail = "('A', 'on', 1, 0, 0)"
        elif name == "unused":
            row[2].append(None)
            detail = "unused mixture"
        elif name in ("float", "boolean"):
            row[0] = 0.0 if name == "float" else False
            detail = "invalid leaf switch"
        else:
            # The changed response still satisfies 0 <= t <= v <= 1.3.
            row[1][3:5] = [0, 0]
            exc = ValueError
            detail = "A000.single"
        broken = list(lines)
        broken[7] = json.dumps(row, separators=(",", ":"))
        reject(name, broken, exc, detail)

    # One integer tick at a box whose first early inequality is tight at the cap.
    # Check a strict interior point so that the public lookup has an unambiguous class.
    unit = 10**11
    r = Fraction(33567, 20000)
    s = r - Fraction(1, 10**14)
    f = Fraction(21723937987, 200000000000)
    cfg = api["Config"](CONFIG)
    stack = list(reversed(api["tables"](cfg)))
    for i, line in enumerate(lines[:7746], 1):
        box = stack.pop()
        if line in ("s", "f"):
            stack.extend(reversed(api["cut"](box, line)))
    kind, low, high, f0, f1 = box
    require(
        kind == 1 and low < s * unit < high and f0 < f * unit < f1 and s > f,
        "Interior test point",
    )
    row = json.loads(lines[i - 1])
    require(row[0] == row[1][0] == 0, "Expected zero switch and zero g")
    v = Fraction(row[1][3], unit)
    # In state A with the first time mode and both aggregate caps active, only g
    # remains on the right of the single-crossing inequality.
    before = (r - s) * v
    after = before - Fraction(1, unit)
    require(after < 0 < before, "Expected a strict change of sign")
    row[1][0] = 1
    broken = list(lines)
    broken[i - 1] = json.dumps(row, separators=(",", ":"))
    reject("one_tick", broken, ValueError, "A011.single")
    results["one_tick"].update(
        line=i,
        s=str(s),
        f=str(f),
        v=str(v),
        valid_margin=str(before),
        invalid_margin=str(after),
    )
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--negative", action="store_true", help="also test eleven damaged copies"
    )
    args = parser.parse_args()
    require(__debug__, "Run with assertions enabled")
    with TemporaryDirectory() as tmp:
        scratch = Path(tmp)
        out = positive(scratch)
        if args.negative:
            out["negative"] = damage(scratch)
    print(json.dumps(out, sort_keys=True, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
