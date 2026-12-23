"""Rebuild the three families of generated Lean modules in dependency order.

The retained Lean data are the source of truth. There is no optimizer or
inference of new inequalities in this program. Every emitted proof is checked
against the known byte digest, then can be checked independently by Lean.
"""

import csv
import ctypes
import re
import subprocess
import sys
from array import array
from contextlib import contextmanager
from itertools import chain
from pathlib import Path
from tempfile import TemporaryDirectory

import decisions
import formulas
from tables import (
    bval,
    digits,
    lab,
    leanfile,
    lit,
    printed,
    reclass,
    sheet_body,
    sheet_frame,
    sheet_ray,
    short,
    span_expr,
    target_at,
    view,
)

from records import encode, pack

HERE = Path(__file__).resolve().parent
DYNAMIC_BANDS = tuple(i for i in range(9, 38) if i not in (17, 25))


def catalog(folder, bands, write):
    """First use determines the order of distinct affine families."""
    known = {}
    for name in ["Brief17", "Brief25", "ProbeStack0", "ProbeStack1", "ProbeStack2"]:
        text = (folder / (name + ".lean")).read_text(encoding="utf-8")
        for symbol in re.findall(r"^theorem (q[0-9a-f]{12})C ", text, re.M):
            assert symbol not in known
            known[symbol] = name
    assert len(known) == 27
    registry = {}
    for i in range(9, 38):
        for leaf in bands[i]:
            for r in leaf:
                for menu in r["menus"]:
                    for order, combo in menu["rows"]:
                        for action, _ in combo:
                            if isinstance(action, str) and action.startswith("child"):
                                continue
                            key = reclass(action, menu["curve"], order)
                            registry.setdefault(key, None)
    assert len(registry) == 2166
    assert len(set(map(short, registry))) == len(registry)
    count = 0
    lines = {}
    weight = 0

    def finish():
        nonlocal count, lines, weight
        if not lines:
            return
        module = f"CatalogD{count:03}"
        write(module, leanfile("".join(lines.values())))
        for key in lines:
            known[key] = module
        count += 1
        lines = {}
        weight = 0

    for arg in registry:
        symbol = short(arg)
        if symbol in known:
            continue
        text = printed(*arg)
        cost = 12 * text.count("typed (g:=") or 1
        if weight + cost > 128 or len(lines) >= 64:
            finish()
        weight += cost
        lines[symbol] = text
    finish()
    assert count == 268 and len(known) == 2166
    return known


def forms(bands, write):
    """Share mass simplices, clock vertices and recession rays separately."""
    known = {}
    count = 0
    lines = {}
    weight = 0

    def finish():
        nonlocal count, lines, weight
        if not lines:
            return
        module = f"FormsD{count:03}"
        write(module, leanfile("".join(lines.values())))
        for key in lines:
            known[key] = module
        count += 1
        lines = {}
        weight = 0

    for i in DYNAMIC_BANDS:
        for leaf in bands[i]:
            for r in leaf:
                for key, build in [
                    ("rayKey", sheet_ray),
                    ("plateKey", sheet_frame),
                    ("bodyKey", sheet_body),
                ]:
                    symbol = r[key]
                    if symbol in known or symbol in lines:
                        continue
                    if key == "bodyKey":
                        cost = 6 + len(view(r)[2]) // 20
                    else:
                        cost = 1 if key == "rayKey" else 2
                    if weight + cost > 200 or len(lines) >= 55:
                        finish()
                    weight += cost
                    lines[symbol] = build(r)
    finish()
    assert count == 57 and len(known) == 2339
    return known


def plain_dot(points, rows):
    """Independent, slower Python version of the optional integer loop."""
    offset = 256 * 10**14
    denominator = 10**16
    out = []
    for i in range(0, len(points), 16):
        x = points[i : i + 16]
        best = max(
            sum(map(int.__mul__, x, rows[k : k + 16])) for k in range(0, len(rows), 16)
        )
        out.append((best + 16 * (2 * offset + 1) + denominator - 1) // denominator)
    return out


@contextmanager
def dot_product(plain):
    if plain:
        yield plain_dot
        return
    with TemporaryDirectory() as tmp:
        library = Path(tmp) / "dot16.so"
        mode = "-dynamiclib" if sys.platform == "darwin" else "-shared"
        subprocess.run(
            [
                "cc",
                "-O3",
                "-std=c11",
                mode,
                "-fPIC",
                str(HERE / "dot16.c"),
                "-o",
                str(library),
            ],
            check=True,
        )
        dot = ctypes.CDLL(str(library)).dot16
        dot.argtypes = [
            ctypes.c_void_p,
            ctypes.c_int,
            ctypes.c_void_p,
            ctypes.c_int,
            ctypes.c_void_p,
        ]
        dot.restype = ctypes.c_int

        def fast(points, rows):
            n, m = len(points) // 16, len(rows) // 16
            assert points.itemsize == rows.itemsize == 8
            assert n * 16 == len(points) and m * 16 == len(rows)
            answer = array("q", [0]) * n
            status = dot(
                points.buffer_info()[0],
                n,
                rows.buffer_info()[0],
                m,
                answer.buffer_info()[0],
            )
            if status:
                raise ArithmeticError(f"dot-product guard {status}")
            return list(answer)

        check = array("q", range(-32, 32))
        assert fast(check, check) == plain_dot(check, check)
        yield fast


def price(op, points, rays, action, order, wide):
    """Income and cost vectors, and the two components for a child test."""
    card = formulas.card(action)
    matrices = formulas.functions(card, wide)
    corners = [[x + 42 for x in op(points, m)] for m in matrices]
    edges = [op(rays, m) for m in matrices]
    cash = [x * 10**12 for x in formulas.charge(card, order)]
    assert all(int(x) == x for x in cash)
    child = [digits(vec) for vec in corners + edges] if len(matrices) > 1 else []
    return (
        [sum(xs) for xs in zip(*corners, strict=True)],
        [sum(xs) for xs in zip(*edges, strict=True)],
        list(map(int, cash)),
        child,
    )


def conjunction(xs):
    result = "true"
    for item in reversed(xs):
        result = f"({item} && {result})"
    return result


def request(m):
    child = "none" if m["child"] == -1 else f"some {m['child']}"
    return f"⟨⟨{m['k']},{m['num']}⟩,{m['h']},{child},{bval(m['curve'])}⟩"


def cell(r, op, codebook, geometry):
    """Emit local supports once and reuse a support only through its equality lemma."""
    b, m, t = (r[k] for k in ("bodyKey", "plateKey", "rayKey"))
    imports = {geometry[b], geometry[m], geometry[t], "CostEntries"}
    name = f"C{r['label']}T{r['tag']}"
    proof = f"""
namespace {name}
def domain := areaFor cell {r["tag"]}
theorem sheetOK : Separated domain (basis par) ({m}.times {b}) {t} :=
  assembly (G0:=domain) (Q:=basis par) {b}V {m}V {t}V
"""
    _, _, ps, rs = view(r)
    points = array("q", chain.from_iterable(ps))
    directions = array("q", chain.from_iterable(rs))
    known = {}
    menus = []
    for j, menu in enumerate(r["menus"]):
        req = f"req{j}"
        elm = (menu["num"] - r["start"]) % 28
        page = menu["num"] - elm
        proof += f"def {req} : Request := {request(menu)}\n"
        cases = []
        for k, (order, combo) in enumerate(menu["rows"]):
            due = lab(order)
            chosen = []
            total = [0] * (len(ps) + len(rs) + 12)
            for action, mult in combo:
                word = reclass(action, menu["curve"], order)
                code = encode(action, mult)
                if word not in known:
                    f, y, u, extra = price(
                        op, points, directions, action, order, r["wide"]
                    )
                    z = "v" + str(len(known)) + "T"
                    known[word] = (z, req, due, code, f + y + u)
                    literal = lit((code, digits(f), digits(y), digits(u)))
                    proof += f"theorem {z} : Supports domain (basis par) {req} {due} {literal} :=\n"
                    if extra:
                        h1, h2, h3, h4 = map(hex, extra)
                        child = int(action[-1])
                        proof += f"  split_covers (u:={h1}) (v:={h2}) (y:={h3}) (z:={h4}) sheetOK (i:={child}) rfl block{child} (by decide +kernel) (by decide +kernel)\n"
                    else:
                        symbol = short(word)
                        imports.add(codebook[symbol])
                        proof += (
                            f"  tight_price sheetOK {symbol}C (by decide +kernel)\n"
                        )
                z, oldreq, olddue, oldcode, vector = known[word]
                if (oldreq, olddue, oldcode) == (req, due, code):
                    chosen.append(z)
                else:
                    chosen.append(f"(reused {z} {req} {due} {hex(code)} rfl)")
                assert len(total) == len(vector)
                for a, fee in enumerate(vector):
                    total[a] += fee * mult
            charge = max(0, *total[len(ps) :])
            assert max(total[: len(ps)]) + 9 * charge < 0
            evidence = "ended"
            for item in reversed(chosen):
                evidence = f"(more {item} {evidence})"
            test = f"selectedCheck domain (basis par) {req} {due}"
            proof += f"""theorem A{j}P{k} : {test}=true := by
  exact dimensioned sheetOK {evidence} {charge} {hex(pack(combo))}
    (Dispatch.page{page}.seen {req} {due} {elm} rfl (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)
"""
            cases.append(test)
        rewrites = ",".join(f"A{j}P{u}" for u in range(len(cases)))
        proof += f"""theorem menu{j} : menuCheck domain (basis par) {req}=true := by
  change {conjunction(cases)}=true
  rw [{rewrites}];rfl
"""
        menus.append((name, req, j))
    return proof + f"end {name}\n", imports, menus


def leaf_proof(leaf, op, codebook, geometry):
    r = leaf[0]
    name = f"L{r['label']}"
    text = f"""
namespace {name}
def par : Target := {target_at(leaf)}
def cell : Cell := ⟨par,{span_expr(r)},{r["plateKey"]}P⟩
"""
    deps = set()
    all_menus = []
    for item in leaf:
        proof, imports, menus = cell(item, op, codebook, geometry)
        text += proof
        deps.update(imports)
        all_menus.extend(menus)
    tests = conjunction(
        [
            f"menuCheck {label}.domain (basis par) {label}.{req}"
            for label, req, _ in all_menus
        ]
    )
    rewrites = ",".join(f"{label}.menu{j}" for label, _, j in all_menus)
    text += f"""
theorem accepted : leafTest {r["w"]} cell=true := by
  change {tests}=true
  rw [{rewrites}];rfl
end {name}
"""
    return text, deps


def batches(bands, op, codebook, geometry, write):
    """File boundaries affect elaboration costs only. Check every leaf exactly once."""
    outside = {leaf[0]["label"]: (i, leaf) for i in DYNAMIC_BANDS for leaf in bands[i]}
    with (HERE / "splits.tsv").open(encoding="ascii") as file:
        reader = csv.DictReader(file, delimiter="\t")
        for row in reader:
            module = row["module"]
            pattern = re.fullmatch(r"RealD([0-9]{2})x([0-9]{3})", module)
            if not pattern:
                raise ValueError(module)
            i, j = map(int, pattern.groups())
            lo, hi = int(row["first_leaf"]), int(row["last_leaf"])
            terms = []
            imports = {"AssembleBand"}
            text = []
            for index in range(lo, hi + 1):
                band, leaf = outside.pop(index)
                assert band == i
                part, used = leaf_proof(leaf, op, codebook, geometry)
                imports.update(used)
                text.append(part)
                terms.append(f"L{index}")
            w = leaf[0]["w"]
            sequence = f"(chosen_empty ({w}:Index).val)"
            for label in reversed(terms):
                sequence = f"(insert_cell {label}.accepted {sequence})"
            names = lab([x + ".cell" for x in terms])
            text.append(
                f"\ntheorem check{i}x{j} : Tested ({w}:Index).val {names} :=\n  {sequence}\n"
            )
            result = leanfile("".join(text), " ".join(sorted(imports))).replace(
                "maxHeartbeats 240000", "maxHeartbeats 750000"
            )
            write(module, result)
    assert not outside


def generate(inputs, write, plain=False):
    bands = decisions.load(inputs)
    codebook = catalog(inputs, bands, write)
    geometry = forms(bands, write)
    with dot_product(plain) as op:
        batches(bands, op, codebook, geometry, write)
