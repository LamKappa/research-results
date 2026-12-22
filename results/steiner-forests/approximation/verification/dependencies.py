"""Trace axiom references in this edition's Lean4Export file.

The conservative dependency walk needs only the exported bytes and Python.
It treats a whole inductive record as a unit, including constructors and
recursor rules. Projections keep the type name. This tool does no type
checking. The optional re-export requires Lean and prebuilt project objects.
"""

from __future__ import annotations

import argparse
from array import array
from collections import Counter, deque
from hashlib import file_digest, sha256
import json
import os
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
STANDARD = {"propext", "Quot.sound", "Classical.choice"}
BODIES = {"def", "thm", "opaque"}
OMIT = ["R67.Price.mixed_known", "R67.Price.Tables.certified"]


def need(value, message):
    if not value:
        raise ValueError(message)


def load(name):
    return json.loads((HERE / (name + ".json")).read_bytes())


def serialized(value):
    return (
        json.dumps(value, sort_keys=True, ensure_ascii=False, indent=2) + "\n"
    ).encode()


def closure(graph, initial):
    reached = set(initial)
    pending = deque(initial)
    while pending:
        for n in graph[pending.popleft()]:
            if n not in reached:
                reached.add(n)
                pending.append(n)
    return reached


def read_graph(path, expected):
    # Three slots per expression. Zero means empty, positive means expression
    # number + 1, negative means the negative of a named constant's ID.
    children = array("i")
    names = {0: ""}
    named = {}
    ids = {}
    edges = {}
    counts = Counter()
    axioms = set()
    h = sha256()
    expr_count = 0
    literals = {"natVal": "Nat", "strVal": "String"}
    metadata = None
    with path.open("rb") as data:
        for raw in data:
            h.update(raw)
            row = json.loads(raw)
            if "ie" in row:
                ie = row.pop("ie")
                need(ie == expr_count and len(row) == 1, "Expression numbering")
                tag, obj = next(iter(row.items()))
                a = b = c = 0
                if tag == "const":
                    a = -obj["name"]
                elif tag == "app":
                    a, b = obj["fn"] + 1, obj["arg"] + 1
                elif tag in ("forallE", "lam"):
                    a, b = obj["type"] + 1, obj["body"] + 1
                elif tag == "letE":
                    a, b, c = obj["type"] + 1, obj["body"] + 1, obj["value"] + 1
                elif tag == "proj":
                    a, b = obj["struct"] + 1, -obj["typeName"]
                elif tag == "mdata":
                    a = obj["expr"] + 1
                elif tag in literals:
                    a = -named[literals[tag]]
                else:
                    need(tag in ("bvar", "sort"), "Unexpected expression " + tag)
                need(max(a, b, c) <= ie, "Forward expression reference")
                children.extend((a, b, c))
                expr_count += 1
                continue
            if "in" in row:
                number = row["in"]
                need(number not in names, "Duplicate name ID")
                piece = row.get("str") or row["num"]
                prefix = names[piece["pre"]]
                atom = str(piece.get("str", piece.get("i")))
                name = (prefix + "." if prefix else "") + atom
                names[number] = name
                if not prefix and name in literals.values():
                    named[name] = number
                continue
            if "il" in row:
                # Universe levels carry no references to declarations.
                continue
            need(len(row) == 1, "Unexpected record")
            tag, obj = next(iter(row.items()))
            if tag == "meta":
                need(metadata is None, "Duplicate metadata")
                metadata = obj
                continue
            record = len(edges)
            counts[tag] += 1
            roots = []
            uses = set()
            if tag == "inductive":
                entries = obj["types"] + obj["ctors"] + obj["recs"]
                for rec in obj["recs"]:
                    for rule in rec["rules"]:
                        roots.append(rule["rhs"])
                        uses.add(rule["ctor"])
            else:
                need(
                    tag in BODIES or tag in ("quot", "axiom"),
                    "Unknown declaration " + tag,
                )
                entries = [obj]
                if tag in BODIES:
                    roots.append(obj["value"])
                if tag == "axiom":
                    axioms.add(names[obj["name"]])
            for item in entries:
                n = item["name"]
                need(n not in ids and n in names, "Bad declaration ID")
                roots.append(item["type"])
                ids[n] = record
            seen = set()
            while roots:
                node = roots.pop()
                if node in seen:
                    continue
                need(0 <= node < expr_count, "Invalid expression reference")
                seen.add(node)
                j = node * 3
                for ref in (children[j], children[j + 1], children[j + 2]):
                    if ref > 0:
                        roots.append(ref - 1)
                    elif ref < 0:
                        uses.add(-ref)
            edges[record] = uses
    need(h.hexdigest() == expected["sha256"], "Export digest mismatch")
    need(
        metadata == expected["meta"] and counts == expected["records"],
        "Record identity",
    )
    need(axioms == STANDARD, "Unexpected axiom set")
    by_name = {names[n]: i for n, i in ids.items()}
    need(len(by_name) == len(ids), "Ambiguous declaration name")
    graph = {i: {ids[n] for n in group} for i, group in edges.items()}
    return graph, by_name, expr_count


def inspect(path, expected, answers, cited, main):
    graph, ids, expr_count = read_graph(path, expected)
    inverse = {i: set() for i in graph}
    for i, children in graph.items():
        for j in children:
            inverse[j].add(i)
    need(answers.keys() <= ids.keys(), "Unexported query")
    reached = closure(graph, [ids[n] for n in answers])
    observed = {n: [] for n in answers}
    for ax in sorted(STANDARD):
        ancestors = closure(inverse, [ids[ax]])
        for n in observed:
            if ids[n] in ancestors:
                observed[n].append(ax)
    diff = {
        n: {"query": answers[n], "traced": a}
        for n, a in observed.items()
        if a != answers[n]
    }
    entries = {}
    for n in main:
        sub = closure(graph, [ids[n]])
        queried = {q for q in answers if ids[q] in sub}
        entries[n] = dict(
            queried=len(queried),
            mapped=len(cited & queried),
            blocks=sum(q.startswith("R67.Price.Tables.ok") for q in queried),
            axiom_references=observed[n],
        )
    need(len(reached) == len(graph), "Unexpected unreachable record")
    withheld = closure(inverse, [ids[n] for n in OMIT])
    subset = sorted(n for n in answers if ids[n] not in withheld)
    need(
        closure(graph, [ids[n] for n in subset]).isdisjoint(withheld),
        "Subset has a withheld ancestor",
    )
    combined = closure(graph, [ids[n] for n in main])
    mapped_outside = sorted(n for n in cited if ids[n] not in combined)
    return dict(
        full_export=expected["sha256"],
        direct_queries=len(observed),
        expression_count=expr_count,
        records=len(graph),
        declaration_names=len(ids),
        records_reached=len(reached),
        all_axiom_references=sorted(STANDARD),
        differences=diff,
        closure_sha256=sha256(serialized(observed)).hexdigest(),
        main=entries,
        map_outside=mapped_outside,
        partial_replay=dict(
            omit_dependencies=OMIT,
            omitted_queries=sorted(answers.keys() - set(subset)),
            subset_queries=len(subset),
            subset_names_sha256=sha256(serialized(subset)).hexdigest(),
            subset_blocks=sum(n.startswith("R67.Price.Tables.ok") for n in subset),
            subset_map_covered=len(cited.intersection(subset)),
        ),
    )


def reexport(work, report, answers):
    """Regenerate one supplementary file with the original exporter."""
    partial = report["partial_replay"]
    selected = sorted(answers.keys() - set(partial["omitted_queries"]))
    need(
        sha256(serialized(selected)).hexdigest() == partial["subset_names_sha256"],
        "Wrong name list",
    )
    formal = HERE.parent / "formal"
    work = work.resolve()
    need(not work.is_relative_to(formal), "Use a detached output directory")
    work.mkdir(parents=True, exist_ok=False)
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_HOME"):
        env.pop(key, None)
    env.update(LEAN_NUM_THREADS="1", LEAN_ABORT_ON_PANIC="1")
    cfg = load("checked")
    cfg["pp_declars"] = selected[:3]
    output = work / "signature-export.log"
    with output.open("xb") as fp:
        subprocess.run(
            ["lake", "--no-cache", "env", "leanexport", "Candidate", "--", *selected],
            cwd=formal,
            stdout=fp,
            env=env,
            check=True,
        )
    with output.open("rb") as fp:
        tag = file_digest(fp, "sha256").hexdigest()
    known = load("replay")["partial_nanoda"]
    need(tag == known["export_id"], "Supplementary export bytes differ")
    need(
        sha256(serialized(cfg)).hexdigest() == known["config"], "Configuration differs"
    )
    (work / "checked.json").write_bytes(serialized(cfg))
    (work / "names.json").write_bytes(serialized(selected))
    print("Matched the separate export of", len(selected), "roots. No checker was run.")


def run(path, subset):
    expected = load("export")
    answers = load("axioms")
    main = load("main")
    mapped = set(load("claims")["roots"])
    report = inspect(path, expected, answers, mapped, main["main_roots"])
    need(report == load("dependencies"), "Dependency record differs")
    need(report["map_outside"] == main["map_outside"], "Main map differs")
    print(
        "Matched",
        report["direct_queries"],
        "queries and",
        report["records"],
        "export records",
    )
    print("Differences between printed sets and constructor-inclusive references")
    print(json.dumps(report["differences"], indent=2, sort_keys=True))
    if subset is not None:
        reexport(subset, report, answers)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "export", type=Path, help="Full signature-export.log from verify.py"
    )
    parser.add_argument(
        "--nanoda-to",
        type=Path,
        help="Regenerate only the partial export in a new directory",
    )
    args = parser.parse_args()
    run(args.export, args.nanoda_to)
