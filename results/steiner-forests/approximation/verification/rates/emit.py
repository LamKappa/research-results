"""Generate fixed literal inputs for the verified arithmetic. Source data only."""

import itertools
import json
import sys
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from pathlib import Path

root = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("assertions required")
if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Pass one unused output directory.")
    target = Path(sys.argv[1])
    target.mkdir(parents=True, exist_ok=False)


# This writer reproduces a particular reviewed stream. Verify new certificates with engine.py.
def fixed(name, expected):
    raw = (root / name).read_bytes()
    if sha256(raw).hexdigest() != expected:
        raise ValueError("different input in " + name)
    return raw.decode("ascii")


END = object()
cfg = json.loads(
    fixed("config.json", "ee194f6fc7e535694a8bcbf1ca1214d27fc54ab303fbd3a46586bbbd8fcac3ef")
)
stream = fixed("tree.tsv", "dddab4ac05f5fd9032887756f7faf8bd8ceb0356c20da41287275569c97b2c58")
T = 10**11
menus = cfg["menus"]
roles = ["ordinary", "anchored", "extra"]
tags = ["ordinary", "priority", "alerted", "capOrd", "capPri", "quiet"]


def literal(q):
    c, x, y, z, u = q
    return "plan " + " ".join(map(str, (max(c, 0), max(-c, 0), x, y, z, u)))


def write(name, t):
    (target / (name + ".lean")).write_text(t.rstrip() + "\n")


def putplans():
    t = """import RP.SF167.Tariff
/-! Plan vertices, in the order specified by the data file. -/
namespace R67.Price
noncomputable section
def vertices : Role → List Plan
"""
    for key, role in zip("npc", roles):
        t += "  | ." + role + " => [" + ",\n      ".join(map(literal, menus[key])) + "]\n"
    t += """
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem vertices_ok (t : Role) : ∀ P ∈ vertices t, P.shape t := by
  cases t <;> decide +kernel

def pick (t : Role) (i : ℕ) := (vertices t)[i]?.getD zero
theorem pick_ok (t : Role) (i : ℕ) : pick t i ∈ vertices t := by
  unfold pick
  by_cases h : i < (vertices t).length
  · rw [List.getElem?_eq_getElem h]; exact List.getElem_mem _
  rw [List.getElem?_eq_none (le_of_not_gt h)]
  change zero ∈ vertices t
  cases t <;> decide +kernel

end
end R67.Price
"""
    write("Vertices", t)


S = T
a, K = cfg["a"], cfg["K"]
nc = menus["n"]
pc = menus["p"] + menus["c"]
both = nc + pc
rows = [
    (1, 0, cfg["r"], 0, S),
    (0, 0, cfg["r"], S, S),
    (2, cfg["r"], cfg["R"], S, S),
    (3, cfg["R"], cfg["R"], S, S),
    (4, cfg["r"], cfg["r"], 0, S),
    (5, cfg["r"], cfg["R"], S, S),
]


def rat(y, den):
    v = F(y, den)
    if not v:
        return "0"
    return ("-" if v < 0 else "") + str(abs(v).numerator) + "/" + str(v.denominator)


def block(b):
    k, *l = b
    return "⟨." + tags[k] + "," + ",".join("grid " + str(y) for y in l) + "⟩"


@lru_cache(None)
def probes(h, f, cap):
    out = []
    for q, z2, l in [(0, 0, -f), (2 * f, 0, f), (S + f, 0, f), (2 * S, S - f, f)]:
        l = S if cap else l
        upper = max(
            a * (S + f)
            + 2 * S * c
            + 2 * (2 * h - 2 * S - q) * x
            + 2 * (2 * h - S - z2) * (y - z)
            + 4 * max(0, h * z + u * l)
            for c, x, y, z, u in pc
        )
        out.append(rat(upper, 4 * S * S))
    return "⟨" + ",".join(out) + "⟩"


@lru_cache(None)
def envelopes(h, f0, f1, cap, pref):
    upper = [
        rat(max(a * S + f1 * c + 2 * (h - j * S) * x for c, x, y, z, u in nc), 2 * S * S)
        for j in (1, 2)
    ]
    upper += [probes(h, f0, cap), probes(h, f1, cap)]
    upper += [
        rat(
            max(
                2 * S * (max(c, 0) - K) + 3 * (h - S) * x + 3 * h * y for c, x, y, z, u in both
            ),
            3 * S * S,
        )
    ]
    for l in [0, 1, 2]:
        upper.append(
            rat(
                max(
                    (2 - l) * (S * (max(c, 0) - K) + (0 if pref else h * y)) + 2 * (h - S) * x
                    for c, x, y, z, u in both
                ),
                2 * S * S,
            )
        )
    return "⟨" + ",".join(upper) + "⟩"


def env(b):
    k, _, h, f0, f1 = b
    return envelopes(h, f0, f1, k == 3, k in (1, 4))


def walk():
    stack = list(reversed(rows))
    for j, record in enumerate(stream.splitlines()):
        index, row = record.split("\t")
        assert index == str(j + 1)
        b = stack.pop()
        if row in ("s", "f"):
            i = 2 if row == "s" else 4
            t = (b[i - 1] + b[i]) // 2
            bl, br = list(b), list(b)
            bl[i] = t
            br[i - 1] = t
            stack.extend([tuple(br), tuple(bl)])
            yield j, b, row, t
        else:
            yield j, b, json.loads(row), None
    assert not stack


def blend(xs):
    left = T
    out = []
    if not xs:
        return "[]"
    for i, mass in xs:
        assert 0 < mass <= left
        left -= mass
        out.append("(%s,%s,%s)" % (i, mass, left))
    assert left == 0
    return "[" + ",".join(out) + "]"


def cell(b, row):
    k, l, h, fl, fh = b
    act, num, plans = row
    g, D, N = num[:3]
    U = ["⟨grid %s,grid %s,grid %s,%s⟩" % (g, D, N, "true" if act else "false")]
    vals = iter(num[3:])
    bags = iter(plans)
    for mode in "AHLXN":
        if k == 2 and mode not in "AH":
            U.append("⟨0,0,[],[],[]⟩")
            continue
        v, t = next(vals), next(vals)
        eligible = mode in "AHL"
        fx = k == 1 and eligible
        prices = fx and l > fh
        pairs = {}
        for sh, qa, qb in itertools.product(
            range(2) if fx else [1],
            range(2) if fx and mode == "A" else [0],
            range(2) if prices else [0],
        ):
            ell = next(vals) if prices else 0
            sig = next(vals) if fx and sh else 0
            pairs[sh, qa, qb] = (ell, sig)
        durations = []
        if fx:
            for sh, qa, qb in itertools.product([0, 1], repeat=3):
                u, s = pairs[sh, qa if mode == "A" else 0, qb if prices else 0]
                durations.append("(%d,%d)" % (u, s))
        real = next(bags) if k in (0, 1) and eligible else []
        alt = next(bags) if k == 1 and eligible else []
        U.append(
            "⟨grid %d,grid %d,[%s],%s,%s⟩"
            % (v, t, ",".join(durations), blend(real), blend(alt))
        )
    assert next(vals, END) is END and next(bags, END) is END
    return "⟨" + ",\n     ".join(U + [env(b)]) + "⟩"


def trees():
    data = iter(walk())

    def part():
        j, b, c, x = next(data)
        if x is None:
            return (j, b, c, x, None, None, 1)
        a = part()
        z = part()
        return (j, b, c, x, a, z, a[-1] + z[-1])

    out = [part() for _ in range(6)]
    assert next(data, END) is END
    return out


def layer(t):
    j, b, c, x, l, h, n = t
    if x is None:
        return "(.leaf " + cell(b, c) + ")"
    return (
        "(."
        + ("price" if c == "s" else "fraction")
        + " (grid "
        + str(x)
        + ")\n   "
        + layer(l)
        + "\n   "
        + layer(h)
        + ")"
    )


def prelude(dep):
    return (
        "\n".join("import RP.SF167." + d for d in dep)
        + """
namespace R67.Price.Tables
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
"""
    )


end = "end\nend R67.Price.Tables"


def node(t):
    j, b, c, x, l, h, n = t
    return f"""
def raw{j} : Table :=
   {layer(t)}
theorem ok{j} : raw{j}.verify {block(b)} = true := by decide +kernel
def part{j} : Checked {block(b)} := ⟨_,ok{j}⟩
"""


def assemble(t):
    j, b, c, x, l, h, n = t
    if n <= 3:
        return node(t)
    s = "byPrice" if c == "s" else "byFraction"
    return f"\ndef part{j} : Checked {block(b)} :=\n  {s} (W:={block(b)}) (grid {x}) part{l[0]} part{h[0]}\n"


def whole():
    ts = trees()
    dependencies = []
    counts = []
    data = []
    pieces = []

    def emit(t):
        if t[-1] <= 3:
            return node(t)
        return emit(t[4]) + emit(t[5]) + assemble(t)

    def join(t):
        j, b, c, x, l, h, n = t
        if n <= 22:
            name = "PricePart" + str(len(dependencies)).zfill(3)
            dependencies.append(name)
            counts.append(n)
            write(name, prelude(["CoverTable"]) + emit(t) + end)
            return
        join(l)
        join(h)
        data.append(assemble(t))

    for t in ts:
        join(t)
    assert sum(counts) == 4811
    print("Total", len(dependencies), "parts", sum(counts), "leaves", max(counts), "largest")
    top = prelude(dependencies) + "".join(data)
    top += "\ndef certified : (k : Kind) → Checked (root k)\n"
    for t in ts:
        j, b = t[:2]
        k = tags[b[0]]
        top += (
            f"  | .{k} => by rw [show root .{k} = {block(b)} by decide +kernel];exact part{j}\n"
        )
    write("PriceTable", top + end)


if __name__ == "__main__":
    putplans()
    whole()
