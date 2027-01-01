# SPDX-License-Identifier: Apache-2.0
"""Checks specific to the cost-dependent LP in version 2 (Python 3.10+)."""
from __future__ import annotations
from pathlib import Path
import hashlib, json, tempfile, re
from collections import defaultdict

ROOT = Path(__file__).resolve().parents[1]
V = ROOT / "verification"
LP = V / "lp"
F = ROOT / "formal"
A = F / "Audit"
ENTRY = "RP.SF165LP.Termination"
SOURCE = "3543a10ff56ae6196dbf6b4736a6d2bbbafb8efdbc241776ed0a967d29e21cd2"
MANIFEST = "a31bcfc35c8f2f23a616c411333d3ce5be190e9e3c1288b85800820902d4cf12"
STD = {"propext", "Classical.choice", "Quot.sound"}

def need(test, detail):
    if not test:
        raise ValueError(detail)

def read(f):
    return json.loads(f.read_bytes())

def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()

def digest(data):
    raw = "".join(f"{v}  {k}\n" for k, v in sorted(data.items()))
    return hashlib.sha256(raw.encode()).hexdigest()

def extra_files():
    src = read(LP / "inputs.json")
    need(sha(LP / "inputs.json") == MANIFEST and digest(src) == SOURCE, "joint source identity")
    original = {p[7:]: h for p, h in read(V / "main.json").items()}
    delta = read(LP / "additional.json")
    need(src == original | delta and not (set(original) & set(delta)), "extension isolation")
    extra = {"formal/" + p: h for p, h in delta.items()}
    extra.update(read(LP / "checks.json"))
    for name, sig in extra.items():
        path = ROOT / name
        need(path.is_file() and path.resolve() == path and sha(path) == sig, name)
    need(len(delta) == 37 and len(src) == 2510, "module and reader entries")
    audit = read(LP / "audit.json")
    new = read(LP / "new-declarations.json")
    need(sha(LP / "new-declarations.json") == audit["name_projection"], "LP declaration map")
    need(len(new) == 263 and not audit["cached_differences"], "LP axiom records")
    for name, rec in new.items():
        need(rec["reported"] == rec["transitive"] and set(rec["reported"]) <= STD, name)
        need(src[rec["file"]] == rec["sha256"], name)
    # Version 2 checks the statement map against the entire formal release.
    claims = read(V / "theorems.json")
    need(claims["input_set_sha256"] == sha(V/"inputs.json") and
         claims["proof_set_sha256"] == MANIFEST, "statement manifest mismatch")
    need(claims["tex_sha256"] == sha(ROOT / "paper.tex")
         and claims["pdf_sha256"] == sha(ROOT / "paper.pdf"), "article differs")
    text = (ROOT / "paper.tex").read_text(encoding="utf-8")
    blocks = re.findall(r"(?s)(\\begin\{(principal|lemma|proposition|claim)\}.*?\\end\{\2\})", text)
    need(len(blocks) == 45 == len(claims["claims"]), "article statements")
    for block, kind in blocks:
        tag = re.search(r"\\label\{((?:lem|prop|thm):[^}]+)\}", block)[1]
        rec = claims["claims"][tag]
        need(hashlib.sha256(block.encode()).hexdigest() == rec["tex_excerpt_sha256"], tag)
        need(rec["tex_start"] == text.count("\n", 0, text.index(block)) + 1, tag)
        need(any(e["new_roots"] for e in rec["anchors"]), tag)
        for e in rec["anchors"]:
            name = e["name"]
            p = e["location"].split("#")[0]
            need(p.startswith("formal/") and src[p[7:]] == e["sha256"], name)
    downstream = read(LP/"replay.json")["independent_checks"]["contracts"]
    linked = read(V/"contracts.json")
    need(len(linked)==20 and set(linked)==set(downstream), "semantic check count")
    for name,x in linked.items():
        p = ROOT/x["path"]
        need(x["digest"]==sha(p) and x["axioms"]==downstream[name] and
             set(x["axioms"])<=STD, name)
        lines=p.read_text(encoding="utf-8").splitlines()
        need(0<x["line"]<=len(lines) and
             lines[x["line"]-1].startswith("theorem "+name.split(".")[-1]+" "), name)
    print(f"Journal {SOURCE} | 36 new modules | 45 statements | 263 LP declarations")
    return extra

def _walk(adj, base):
    seen = set(base)
    todo = list(base)
    while todo:
        for dep in adj[todo.pop()]:
            if dep not in seen:
                seen.add(dep)
                todo.append(dep)
    return seen

def plan(driver, base):
    graph = driver.modules(F, ENTRY)
    ext = {n for n in graph if n not in base}
    need(ext == set(read(LP / "order.json")), "the LP branch has missing or unrelated inputs")
    done = set(base)
    for name in read(LP / "order.json"):
        need(graph[name] <= done, name)
        done.add(name)
    need(len(done) == 2506, "combined module count")
    print("Joint imports", len(done), "modules including Candidate")
    return graph, ext

def run(lean, parse, all_names):
    def use(name, env=None):
        return lean((A / (name + ".lean")).read_text(encoding="utf-8"), env)
    lab = lean((F / "Journal.lean").read_text(encoding="utf-8"))
    entries = parse("\n".join(row for row in lab.splitlines() if "depends on axioms:" in row))
    expect = read(LP / "audit.json")
    need(set(entries) == set(expect["primary"]) and all(set(k) == STD for k in entries.values()),
         "journal root axiom check")
    for name, checks in [("SpecReview", 14), ("BoundaryReview", 6)]:
        got = parse(use(name))
        need(len(got) == checks and all(set(k) <= STD for k in got.values()), name)
    need(parse(use("JournalNames")) ==
         {n: v["reported"] for n, v in read(LP / "new-declarations.json").items()},
         "the list of axiom dependencies changed")
    report = use("JournalModules")
    expected = set(read(LP / "order.json"))
    need(set(re.findall(r"audit accepted (\S+) ", report)) == expected, "module audit")
    need("DECLARATIONS 495 VALUES 486 THEOREMS 388" in report, "body recheck")
    gen = read(LP / "generated.json")
    need(sorted(re.findall(r"GENERATED (\S+)", report)) == gen["unused_compiler_rec"],
         "unexpected compiler helpers")
    if all_names:
        with tempfile.TemporaryDirectory(prefix="sf-lp-proof-") as d:
            tmp = Path(d)
            use("JournalInventory", {"C21_AUDIT": str(tmp / "inventory.tsv")})
            use("JournalOuter", {"C21_FRONTIER": str(tmp / "outer.tsv")})
            walk(tmp, use("JournalCopyBodies"), expect, gen)
    print("PASS supplementary specifications, LP statements, bodies and printed axioms")

def walk(tmp, bodies, expect, gen):
    """Use a union of the dependencies of every kernel-checked copy."""
    nodes, modules, flags, aliases, includes = {}, set(), {}, set(), set()
    for row in (tmp / "inventory.tsv").read_text(encoding="utf-8").splitlines():
        tag, data = row.split("\t", 1)
        if tag == "MODULE":
            modules.add(data)
        elif tag == "ALIAS":
            aliases.add(tuple(data.split("\t")))
        elif tag == "ITEM":
            m, (n, (kind, (_, (_, (f, uses))))) = json.loads(data)
            need(n not in nodes and kind != "axiom" and m in modules, n)
            nodes[n] = set(uses)
            flags[n] = f
            if m.startswith("RP.SF165LP."):
                includes.add(n)
        else:
            need(tag == "DONE" and int(data.split("\t")[0]) == len(nodes), "truncated scope")
    need(len(modules) == 2506 and len(nodes) == expect["declarations"], "module scope")
    need(len(aliases) == expect["aliases"] and len(includes) == expect["new_declarations"],
         "declaration scope")
    copies = defaultdict(dict)
    for row in bodies.splitlines():
        if row.startswith("CHECKED "):
            item = json.loads(row[8:])
            need(item["sameType"], item["name"])
            copies[item["name"]][item["module"]] = item
        else:
            need(row == "DONE 429 201", "body check incomplete")
    need({(n, m, x["moduleIndex"]) for n, d in copies.items() for m, x in d.items()
          if not x["indexed"]} == aliases, "missed duplicate declarations")
    need(len(copies) == 201 and sum(map(len, copies.values())) == 429, "duplicate counts")
    differences = set()
    for n, decls in copies.items():
        base = nodes[n].copy()
        need(sum(x["indexed"] for x in decls.values()) == 1, n)
        for item in decls.values():
            change = base ^ set(item["uses"])
            if change:
                need(len(change) == 2 and all(i.startswith("_private.") and
                     i.endswith("match_1.splitter") for i in change), n)
                differences.add(n)
            nodes[n].update(item["uses"])
    need(differences == set(gen["variants"]), "copy dependency drift")
    local = set(nodes)
    ax = set()
    for row in (tmp / "outer.tsv").read_text(encoding="utf-8").splitlines():
        if row.startswith("ITEM "):
            n, (kind, (unsafe, (partial, uses))) = json.loads(row[5:])
            need(n not in nodes and not unsafe and not partial, n)
            if kind == "axiom":
                ax.add(n)
            nodes[n] = set(uses)
        else:
            need(row.startswith("START ") or row == "END " + str(expect["outside"]), "frontier")
    need(len(nodes) - len(local) == expect["outside"] and ax == STD, "external dependencies")
    rev = defaultdict(set)
    for n, reach in nodes.items():
        for v in reach:
            need(v in nodes, v)
            rev[v].add(n)
    requirements = {n: set() for n in nodes}
    for a in ax:
        for n in _walk(rev, {a}):
            requirements[n].add(a)
    new = read(LP / "new-declarations.json")
    for n, row in new.items():
        need(set(row["transitive"]) == requirements[n], n)
    all_used = set()
    for root, rec in expect["primary"].items():
        dependencies = _walk(nodes, {root})
        need(requirements[root] == STD and len(local & dependencies) == rec["project"], root)
        need({n for n, v in new.items() if root in v["reached_by"]} == dependencies & new.keys(), root)
        all_used |= dependencies
    need(len(all_used & local) == expect["project_used"], "used closure")
    need(not (all_used & differences) and not (all_used & set(gen["unused_compiler_rec"])),
         "a different compiler helper is used")
    need(not any(any(flags[x][2:4]) for x in all_used & local), "unsafe or partial proof support")
    need(not (set(expect["unused"]) & all_used), "legacy proof leaf entered the revised theorem")
    for claim in read(V / "theorems.json")["claims"].values():
        for a in claim["anchors"]:
            need(bool(a["new_roots"]) == (a["name"] in all_used), a["name"])
    print("PASS uncached dependency scan", len(all_used & local), "reachable project declarations")

