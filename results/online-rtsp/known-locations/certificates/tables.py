"""Compute the standard tables of vertex factors and offer rows.

Sheet and Invoice literals have 16 columns. The 128-bit lanes in the
certificate hold shifted integers. All bit packing here uses unbounded
Python integers. The literal order is significant for this edition.
"""

from fractions import Fraction as Q
from hashlib import sha256
from itertools import product

import formulas as price

from records import tags

K = 10**14
L = 10**12
off = 256 * K
pad = 2**58
S = Q(3, 2)
AA = price.AA
zero = Q(0)
one = Q(1)


def vertices(r):
    """Fixed order of the product vertices and recession rays in FiniteArea."""
    X = r["X"]
    M = r["M"]
    a, B, pen = [Q(x, y) for x, y in zip(r["p"], [1000, 1000, 100])]
    tag = r["tag"]
    t = 1 - B - S * a
    e = 1 + ((1 - S * a) / pen if pen else zero)
    k = a * (pen - S + S * a) / (1 - S * a) if pen else zero
    openY = (not pen) and a != 0
    kink = t / 2 if openY else t / e
    xs = list(X) + ([kink] if X[0] < kink < X[1] else [])
    slack = {0: [zero], 2: [Q(12, 1000)]}.get(tag, [zero, Q(12, 1000)])
    inc = {3: [zero, Q(2, 100)], 4: [Q(2, 100)]}.get(tag, [zero])
    rows = []
    for x in xs:
        ys = list(dict.fromkeys([zero, x, min(t - x, x)])) if openY else [zero]
        for y, s, A in product(ys, slack, inc):
            F = a * (t - e * x - y)
            axes = [(zero,) * 4] if F <= 0 else []
            if F > 0:
                for i, f in enumerate((one, k, one - a, a)):
                    if f > 0:
                        axes.append(tuple(F / f if j == i else zero for j in range(4)))
            for l, v, p, h in axes:
                loss = l + v + A
                for j, m in product(range(4 if loss else 1), M):
                    q = [S * y for y in m]
                    q[j] -= loss
                    rows.append(
                        (
                            one,
                            x,
                            S - loss,
                            B + p - v - A,
                            one + AA * (1 + x + h) + p,
                            s,
                            y,
                            *q,
                            p,
                            *m,
                        )
                    )
    ray = [
        (
            zero,
            zero,
            zero,
            one,
            one,
            zero,
            zero,
            zero,
            zero,
            zero,
            zero,
            one,
            zero,
            zero,
            zero,
            zero,
        ),
        (zero,) * 4 + (AA,) + (zero,) * 11,
    ]
    if tag in [0, 2]:
        ray.append((zero,) * 5 + (one,) + (zero,) * 10)
    for both in range(1 if tag == 3 else 2):
        for j in range(4):
            q = [zero] * 16
            q[2] = q[j + 7] = -one
            q[3] = -one if both else zero
            ray.append(tuple(q))
    return rows, ray


def matrix(rows):
    return [tuple(x * K // 1 for x in row) for row in rows]


def digits(row):
    assert all(0 <= x + pad < 2 * pad for x in row)
    return int.from_bytes(
        b"".join((y + pad).to_bytes(16, "little") for y in row), "little"
    )


def colcode(xs):
    assert all(-off <= x <= off for x in xs)
    return int.from_bytes(
        b"".join((x + off).to_bytes(16, "little") for x in xs), "little"
    )


def sheet(series):
    assert all(len(t) == 16 for t in series)
    return (
        "⟨"
        + str(len(series))
        + ",[\n  "
        + ",\n  ".join(hex(colcode(x)) for x in zip(*series, strict=True))
        + "]⟩"
    )


def lines(desc, wide):
    q = price.functions(price.card(desc), wide)
    assert len(q) == 1
    mat = q[0]
    return [tuple(mat[j : j + 16]) for j in range(0, len(mat), 16)]


def lit(x):
    return "⟨" + ",".join(map(hex, x)) + "⟩"


def view(r):
    vs, rs = vertices(r)
    M = [(zero,) * 7 + tuple(S * x for x in m) + (zero,) + m for m in r["M"]]
    X = [tuple(x - y for x, y in zip(v, M[0], strict=True)) for v in vs[::4]]
    A = matrix(M)
    B = matrix(X)
    F = [tuple(x + y for x, y in zip(a, b)) for b in B for a in A]
    assert len(vs) == len(F) and all(
        0 <= y - x <= 1 for a, b in zip(F, matrix(vs)) for x, y in zip(a, b)
    )
    return A, B, F, matrix(rs)


def compact(X, stride):
    """One column at a time, spacing the repeated fixed parts four lanes apart."""
    assert X and all(
        len(row) == 16 and all(-off // 2 <= a <= off // 2 for a in row) for row in X
    )

    def lane(z):
        b = b"\0" * (16 * (stride - 1))
        return int.from_bytes(
            b.join((x + off // 2).to_bytes(16, "little") for x in z), "little"
        )

    return (
        "⟨"
        + str(len(X))
        + ",["
        + ",".join(hex(lane(u)) for u in zip(*X, strict=True))
        + "]⟩"
    )


def bval(b):
    return "true" if b else "false"


def lab(sl):
    return "[" + ",".join(map(str, sl)) + "]"


def point(v):
    return "(quad " + " ".join("(" + str(x) + "/40)" for x in v) + ")"


def fingerprint(c):
    return sha256(str(c).encode()).hexdigest()[:12]


def reclass(desc, wide, o):
    """Only share row families that have the same observation and price dependence."""
    v = price.card(desc)
    if type(desc) == str:
        return (v, 0, ())
    tag = desc[0]
    head = tag[1:] if tag.startswith("y") else tag
    keep = (
        wide
        if head
        in ["kept", "mix", "twig", "head", "fhead", "later", "flater", "local", "last"]
        else 0
    )
    order = o if head in ["last", "clast"] else ()
    return v, keep, order


def split_fee(D, wide):
    rows = lines(D, wide)
    if D[0] == "kept":
        return [rows[j :: len(D[1])] for j in range(len(D[1]))]
    if D[0] in ["mix", "twig", "tmix", "ttwig"]:
        return [rows[j :: D[1]] for j in range(D[1])]
    return [rows]


def kind(desc):
    assert desc[0] in ["old", "forest"]
    return int(desc[0] == "forest"), [j // 25000 for j in desc[1:]]


def header(desc, wide):
    tag = tags.index(desc[0])
    geo = tag >= 25
    if geo:
        tag -= 11
    assert tag in range(14, 20)
    i = desc[1]
    j = desc[-2]
    q = desc[-1] // 25000
    w = str(bool(wide)).lower()
    f = str(tag in [17, 19]).lower()
    z = str(geo).lower()
    table = (
        f"(mainRows {w})"
        if tag not in [15, 16]
        else ("oldRows" if tag == 15 else "narrow")
    )
    return table, f"{i} {j} ({q}/40) {f} {z}"


def short(c):
    return "q" + fingerprint(c)


def standard(desc, wide=0, order=()):
    c = price.card(desc)
    t = c if isinstance(c, str) else c[0]
    b = bval(wide)
    v = lab(order)
    if t in ["old", "forest"]:
        flag, ks = kind(desc)
        y = bval(flag)
        m = point(ks)
        ticket = f"(.bulk {y} {m})"
        return ticket, None
    if type(c) == str:
        if c == "plain":
            return ".plain", [("ordinary", "directLine", "primary", "primary_exact")]
        for txt, tt in [
            ("oldtotal", ".oldBound"),
            ("reserve", ".reserveBound"),
            ("capLive", "liveCap"),
            ("miss", "absent"),
            ("cap", "cap"),
        ]:
            if c in ["oldtotal", "reserve"] and txt == c:
                return tt, None
            if c.startswith(txt) and c[-1].isdigit():
                return f"(.{tt} {c[-1]})", None
        raise ValueError(c)
    q = f"({c[-1] // 25000}/40)"
    i = c[1]
    if t == "measured":
        return f"(.measured {i} {q})", [
            (
                "ordinary",
                f"basicLine ((feature (.remain {i})).times {q}) (liveTrial {i} {q})",
                f"normalVector (unitAt {i} {q}) zeroP",
                f"live_time {i} {q}",
            )
        ]
    if t == "kept":
        ks = [x // 25000 for x in c[2:]]
        m = point(ks)
        mask = sum(1 << j for j in i)
        sel = f"(fun j : Index => ((({mask}:Nat) >>> j.val)%2 == 1))"
        t = f"(.keep {b} {sel} {m})"
        return t, [
            (
                f"(mainRows {b})",
                f"holdLine {sel} {m} {j}",
                f"keepMatrix {sel} {m} {j}",
                f"hold_form {sel} {m} {j}",
            )
            for j in i
        ]
    if t in ("mix", "twig", "tmix", "ttwig"):
        n, a, amt = c[1:4]
        rate = f"((22+{(amt - 1100000) // 50000})/20)"
        tab = bval(t.startswith("t") and len(t) > 4 or t == "tmix")
        forest = bval(t in ["mix", "tmix"])
        return (
            f"(.mix {b} {tab} {n} {a} {q} {rate} {forest})",
            [
                (
                    f"(mixTable {b} {tab})",
                    f"mixLine {n} {a} {q} {rate} {forest} {j}",
                    f"mixArray {n} {a} {q} {rate} {forest} {j}",
                    f"mix_issue {n} {a} {q} {rate} {forest} {j}",
                )
                for j in range(n)
            ],
        )
    if t in ("clast", "clocal", "last", "local"):
        table = "narrow" if t[0] == "c" else f"(mainRows {b})"
        stamp = f"({c[2]}/1000000)"
        last = bval(t.endswith("last"))
        return f"(.stamp {table} {i} {q} {stamp} {last})", [
            (
                table,
                f"stampedLine {i} {q} {stamp} (observedCharge {v} {i} {last})",
                f"seenRegister {i} {q} {stamp}",
                f"seen_line {v} {i} {q} {stamp} {last}",
            )
        ]
    l, h = header(desc, wide)
    return f"(.openAt {l} {h})", [
        (l, "headLine " + h, "scheduleHead " + h, "express_head " + h)
    ]


def printed(c, wide, o):
    f = short((c, wide, o))
    desc = c if type(c) == str else [list(x) if type(x) == tuple else x for x in c]
    t = desc if type(desc) == str else desc[0]
    ticket, series = standard(desc, wide, o)
    cash = hex(digits([int(x * L) for x in price.charge(c, o)]))

    def goal(sheets):
        return f"theorem {f}C : Printed (Ticket.forms {lab(o)} {ticket}) {sheets} {cash} :="

    if t in ("old", "forest"):
        v, ks = kind(desc)
        flag = bval(v)
        p = point(ks)
        z = "(quad " + " ".join(f"stream{v}q{k}" for k in ks) + ")"
        m = f"(bulkSheet {flag} {p} knownF knownV {z})"
        bs = "\n".join(f"    · exact ready{v}q{k}" for k in ks)
        return f"""
def {f} : Sheet := {m}
{goal(f"[{f}]")} by
  have rates : ∀ i, Quota {flag} ({p} i) ({z} i) := by
    intro i
    rcases choices i with rfl|rfl|rfl|rfl
{bs}
  exact (priced_bulk (u:={cash}) (q:={p}) (r:={z}) readyF readyV rates (by decide +kernel)).stack
"""
    if not series:
        mat = sheet(lines(desc, wide))
        return f"""
def {f} : Sheet := {mat}
{goal(f"[{f}]")} by
  apply Rows.stack
  constructor
  · exact bindRows (by decide +kernel) (by decide +kernel)
  · intro e;exact Bool.false_ne_true (congrArg List.isEmpty e)
  · decide +kernel
"""
    mats = split_fee(desc, wide)
    sheets = []
    k = ""
    heads = []
    for j, ((l, w, h, e), rows) in enumerate(zip(series, mats, strict=True)):
        name = f + "r" + str(j)
        sheets.append(name)
        heads.append(name + "E")
        mat = sheet(rows)
        k += f"""
def {name} : Sheet := {mat}
theorem {name}E : Rows ({l}.map ({w})) {name} {cash} :=
  typed (g:={h}) ({e}) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
"""
    k += goal(lab(sheets))
    if t in ("mix", "twig", "tmix", "ttwig", "kept"):
        members = list(c[1]) if t == "kept" else list(range(c[1]))
        if t == "kept":
            mask = sum(1 << j for j in members)
            sel = f"(fun j : Index => ((({mask}:Nat) >>> j.val)%2 == 1))"
            p = point([x // 25000 for x in c[2:]])
            lam = f"fun j => (mainRows {bval(wide)}).map (holdLine {sel} {p} j)"
        else:
            sel = f"(inner {c[1]})"
            l, w, _, _ = series[0]
            lam = f"fun j => {l}.map ({w[:-1]}j)"
        ar = {1: "one", 2: "two", 3: "three"}[len(heads)]
        eq = " ".join(f"({name}:={i})" for name, i in zip("abc", members))
        k += f"""\n  join_{ar} (l:=members {sel}) (f:={lam}) {eq} (by decide +kernel) {" ".join(heads)}
"""
    else:
        k += " " + heads[0] + ".stack\n"
    return k


def leanfile(body, mods="StackBranches", ns="Booklet"):
    return (
        "".join("import Candidate." + v + "\n" for v in mods.split())
        + f"""
namespace OnlineRTSP.Deterministic.Columns.{ns}
set_option maxRecDepth 8192
set_option maxHeartbeats 240000
"""
        + body
        + f"\nend OnlineRTSP.Deterministic.Columns.{ns}\n"
    )


def form_expr(r):
    e = f"(roots {r['w']})"
    for i, j in r["expr"]:
        e = f"(bisect {e} {i} {j})"
    return e


def span_expr(r):
    return "⟨" + ",".join(map(str, r["span"])) + "⟩"


def sheet_body(r):
    key = r["bodyKey"]
    k = r["tag"]
    a, b, c = r["p"]
    md = view(r)[1]
    return f"""
def {key}B : Cell := ⟨⟨0,{a},{b},{c},false,.whole (.plain ⟨0,0⟩)⟩,{span_expr(r)},roots 0⟩
def {key} : Sheet := {compact(md, 4)}
theorem {key}V : ReadyHalf (stencil (areaFor {key}B {k})) (fixedPart (basis {key}B.target)) 4 {key} :=
  certifyHalf (by decide +kernel) (by decide +kernel)
"""


def sheet_frame(r):
    key = r["plateKey"]
    M = r["M"]
    x = matrix([(zero,) * 7 + tuple(S * f for f in m) + (zero,) + m for m in M])
    return f"""
def {key}P : Simplex := {form_expr(r)}
def {key} : Sheet := {compact(x, 1)}
theorem {key}V : ReadyHalf universe4 (variablePart {key}P) 1 {key} :=
  certifyHalf (by decide +kernel) (by decide +kernel)
"""


def sheet_ray(r):
    key = r["rayKey"]
    t = r["tag"]
    q = view(r)[3]
    return f"""
def {key}B : Cell := ⟨⟨0,0,0,0,false,.whole (.plain ⟨0,0⟩)⟩,⟨0,1,1⟩,roots 0⟩
def {key} : Sheet := {sheet(q)}
theorem {key}V : Sealed (rays (areaFor {key}B {t})) Ray.raw {key} :=
  bindRows (by decide +kernel) (by decide +kernel)
"""


def target_at(cases):
    r = cases[0]
    sig = tuple(e["tag"] for e in cases)
    gates = []
    for a in cases:
        assert (a["span"], a["M"], a["label"], a["p"], a["wide"]) == (
            r["span"],
            r["M"],
            r["label"],
            r["p"],
            r["wide"],
        )
        ms = a["menus"]
        gates.append(
            ("(.plain " if len(ms) == 1 else "(.fork ")
            + " ".join(f"⟨{m['k']},{m['num']}⟩" for m in ms)
            + ")"
        )
    kind = {(0,): "whole", (1, 2): "slack", (3, 4, 2): "work"}[sig]
    return f"⟨{r['label']},{','.join(map(str, r['p']))},{bval(r['wide'])},.{kind} {' '.join(gates)}⟩"
