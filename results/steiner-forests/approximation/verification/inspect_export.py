"""Read declaration identities from a Lean 4 export. Does not check proof terms."""

from __future__ import annotations

import json
from collections import Counter
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
KINDS = {"T": "thm", "D": "def", "O": "opaque", "I": "inductive"}
SCOPE = {"Classical.choice", "propext", "Quot.sound"}


def require(p, msg):
    if not p:
        raise ValueError(msg)


MAIN = sorted(
    [
        "R67.Input.Sparse.complete",
        "R67.Input.Sparse.printed",
        "R67.Input.Sparse.storage",
        "R67.Wire.table_sep",
        "Tempo.Joint.complete",
        "Tempo.Source.Toss.expected",
    ]
)


def inspect(path, main=False):
    queries = json.loads((HERE / "declarations.json").read_bytes())
    ids = {0: ""}
    declarations = {}
    totals = Counter()
    checksum = sha256()
    metadata = None
    size = 0
    with path.open("rb") as f:
        for raw in f:
            checksum.update(raw)
            size += len(raw)
            if not raw.startswith(
                (
                    b'{"meta":',
                    b'{"in":',
                    b'{"def":',
                    b'{"thm":',
                    b'{"inductive":',
                    b'{"opaque":',
                    b'{"quot":',
                    b'{"axiom":',
                )
            ):
                continue
            record = json.loads(raw)
            if "meta" in record:
                require(metadata is None, "duplicate metadata")
                metadata = record["meta"]
                continue
            if "in" in record:
                pos = record["in"]
                require(pos not in ids, "duplicate name ID")
                item = record.get("num") or record["str"]
                prefix = ids[item["pre"]]
                atom = str(item.get("str", item.get("i")))
                ids[pos] = prefix + "." + atom if prefix else atom
                continue
            require(len(record) == 1, "unknown declaration record")
            kind, item = next(iter(record.items()))
            totals[kind] += 1
            if kind in {"thm", "def", "opaque"}:
                require("value" in item, "missing body")
            if kind == "inductive":
                for ctor in item["ctors"] + item["recs"]:
                    require(not ctor["isUnsafe"], "unsafe inductive auxiliary")
            for decl in item["types"] if kind == "inductive" else [item]:
                require(
                    not decl.get("isUnsafe", False) and decl.get("safety", "safe") == "safe",
                    "unsafe declaration",
                )
                name = ids[decl["name"]]
                require(name not in declarations, "duplicate name " + name)
                declarations[name] = kind
    selected = {}
    if main:
        missing = sorted(set(MAIN) - declarations.keys())
        require(not missing, "Missing main entries " + str(missing))
        selected["main_roots"] = MAIN
        narrower = {n: r for n, r in queries.items() if n in declarations}
        claimed = json.loads((HERE / "claims.json").read_bytes())["roots"]
        selected["map_covered"] = len(narrower.keys() & claimed.keys())
        selected["map_outside"] = sorted(claimed.keys() - narrower.keys())
        selected["rate_proof_blocks"] = sum(
            1 for n in narrower if n.startswith("R67.Price.Tables.ok")
        )
        queries = narrower
    for name, d in queries.items():
        require(
            declarations.get(name) == KINDS[d["kind"]],
            "missing or different declaration " + name,
        )
    axioms = {n for n, k in declarations.items() if k == "axiom"}
    require(axioms == SCOPE, "unexpected axiom set")
    require(metadata is not None, "missing export metadata")
    return dict(
        meta=metadata,
        sha256=checksum.hexdigest(),
        bytes=size,
        records=dict(totals),
        indexed_declarations=len(queries),
        kinds=dict(Counter(declarations[n] for n in queries)),
        axioms=sorted(axioms),
        **selected,
    )


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    parser.add_argument("--main", action="store_true", help="expect the six-entry export only")
    opt = parser.parse_args()
    print(json.dumps(inspect(opt.path, opt.main), ensure_ascii=False, indent=2, sort_keys=True))
