# SPDX-License-Identifier: Apache-2.0
"""Exact, unpacked cross-check for the finite inequalities.

Run with Python 3.11+ from any directory. Uses only the standard library.
Reads the supplied Lean literals as text. It never executes the Lean sources
and it performs no network operations or file writes. It checks the finite
certificates, not the continuous reduction or the graph algorithm.
"""

import json, re, hashlib, itertools, collections
from fractions import Fraction as Q
from pathlib import Path
from functools import cache

if not __debug__:
    raise RuntimeError("Use normal Python assertions. Disable -O and -OO.")

R = Path(__file__).resolve().parent
P = R / "formal/DD"
D = P / "Tile"


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def check_release():
    root = R / "formal"
    files = {}
    for folder in ("DD", "KSum", "Steiner", "Research"):
        for f in (root / folder).rglob("*.lean"):
            files[f.relative_to(R).as_posix()] = sha(f)
    for f in root.glob("*.lean"):
        files[f.relative_to(R).as_posix()] = sha(f)
    for name in ["lean-toolchain", "lakefile.toml", "lake-manifest.json"]:
        files["formal/" + name] = sha(root / name)
    text = json.dumps(files, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
    if (
        hashlib.sha256(text.encode()).hexdigest()
        != "2c37130ddeaede8872945dbe8d7c6d64520f57893d3bf59614d887daa444a16d"
    ):
        raise ValueError("The Lean source set differs from the checked edition.")
    return files


ledger = check_release()


def inp(p):
    text = p.read_bytes()
    assert hashlib.sha256(text).hexdigest() == ledger[p.relative_to(R).as_posix()]
    return text.decode("utf-8")


tariff = R / "certificates/prices.json"
assert sha(tariff) == "9f32764c62d85e1c0f4854f16cb00b30d17dd96c34678651fb97736b73fb451d"
table = json.loads(tariff.read_text())
assert table["denominator"] == 10**12 and table["margin_denominator"] == 250000
tdata = inp(D / "Data.lean")
order = ["N" + str(i) for i in range(22)] + ["Z" + str(i) for i in range(36)]
assert set(order) == set(table["rows"])
assert [
    (int(i), n, json.loads(a))
    for i, a, n in re.findall(r"\| (\d+) => (\[.*?\]) -- ([NZ]\d+)", tdata)
] == [(i, n, table["rows"][n]) for i, n in enumerate(order)]
for tag in ("hinge", "slope"):
    assert (
        json.loads(re.search(r"def " + tag + r"Data : List ℤ := (\[.*?\])", tdata)[1])
        == table[tag + "s"]
    )
assert "((l[i]?).getD 0:ℚ)/1000000000000" in tdata
price = [[Q(b, 10**12) for b in table["rows"][n]] for n in order]
slopes = [Q(s, 10**12) for s in table["slopes"]]
hinges = [Q(h, 10**12) for h in table["hinges"]]
s = Q(43, 250)
h = 1 - s
L = h**4 / 4
tau = h**3 / 3 - L
B = h + h * h / 2 + tau
E = L - h**5 / 5
E2 = E - h**5 / 5 + h**6 / 6
E3 = E2 - h**5 / 5 + h**6 / 3 - h**7 / 7
delta = s * s / 2
d3 = s**3 / 3
e = delta - d3
e3 = e - d3 + s**4 / 4
D0 = delta + e
m = Q(5, 18) - s - L
cherry = (Q(23, 18) - B + tau - delta) / 2
mu = Q(1, 250000)
eta = Q(1, 10**12)
W0 = 10**13
beta = Q(23, 18) - Q(1, 10**11)
assert D0 + (e + e3) + (e + 2 * e3) == Q("0.088935065792") < Q(1, 10)
assert h + L + 2 * Q(".064") + Q(".050") + Q(".10") / 2 + 2 * Q(".045") + e3 + Q(".001") < Q(
    23, 18
)
assert beta * (1 + Q(2, 3) * eta + eta / 20) <= beta + eta
final_gap = Q(23, 18) - (beta + eta) * (1 + Q(4, W0))
assert final_gap > 0
angles = [Q(v, 200) for v in (0, 50, 75, 100, 116, 128, 140)]
breaks = [0, Q(1, 4), Q(1, 2), Q(4, 5), 1]


def lo(k):
    return angles[k] if k < 6 else 0


def hi(k):
    return angles[k + 1] if k < 6 else 0


turns = [(3 * a, 3 * b, -a - b) for (a, b) in ((0, 1), (-1, 1), (5, 4), (1, 2), (5, 1), (2, 1))]
# The seven meshes are derived by rational line intersections.
grid = []
mesh = []
for j in range(7):
    lines = (
        [(1, 0, 0), (1, 0, -1), (0, 1, -lo(j)), (0, 1, -hi(j))]
        + [(6, 0, -i) for i in range(1, 6)]
        + (turns if j < 6 else [])
    )
    grid.append(lines)
    pts = set()
    for (a, b, c), (d0, e0, f0) in itertools.combinations(lines, 2):
        det = a * e0 - b * d0
        if det:
            r0 = Q(b * f0 - e0 * c, det)
            q0 = Q(d0 * c - a * f0, det)
            if 0 <= r0 <= 1 and lo(j) <= q0 <= hi(j):
                pts.add((r0, q0))
    mesh.append(sorted(pts))
assert len(mesh) == 7 and max(map(len, mesh)) <= 30
nodedata = inp(D / "Nodes.lean").partition("def mesh")[2].partition("theorem frame")[0]
published = [
    [(Q(a), Q(b)) for a, b in re.findall(r"\(([\d/]+), ([\d/]+)\)", l)]
    for l in re.findall(r"\| [0-5_] => \[(.*?)\]", nodedata, re.S)
]
assert mesh == published


@cache
def edge_price(n, r):
    i = min(5, int(6 * r))
    z = 6 * r - i
    return price[n][i] * (1 - z) + price[n][i + 1] * z


def arc(j, r, q):
    return slopes[j] * (q - lo(j)) + sum(
        k * abs(a * r + b * q + c) / 3 for k, (a, b, c) in zip(hinges, turns)
    )


# Ordered layouts and allowed decisions, generated independently of the witnesses.
def jobs():
    for i in "TCNZ":
        for j in "CNZ":
            for ty in "Z" if "Z" in (i, j) else "NZ":
                nlast = 18 if ty == "N" else 32
                for st in range(nlast + 4):
                    delay = st in (8, 9, 12, 13, nlast, nlast + 1)
                    if i == "T":
                        for d in range(6 if j == "Z" else 4 if j == ty == "N" else 1):
                            yield i, j, ty, st, d, False, 0, 0
                    elif not delay:
                        upperZ = ty == "Z" and 14 <= st < nlast
                        splittable = i != "C" and j != "C" and (st in (4, 5) or upperZ)
                        for d in range(3 if splittable else 2):
                            if d == 2 and upperZ:
                                for a, b in itertools.product(range(4), repeat=2):
                                    yield i, j, ty, st, d, False, a, b
                            else:
                                yield i, j, ty, st, d, False, 0, 0
                                if upperZ and (i, j)[d] == "C" and i != j:
                                    yield i, j, ty, st, d, True, 0, 0


# A homogeneous row is a sparse map from variable index to rational coefficient.
class Lin(dict):
    def __add__(self, other):
        z = Lin(self)
        for k, v in other.items():
            z[k] = z.get(k, 0) + v
        return z

    def __sub__(self, other):
        return self + (-other)

    def __neg__(self):
        return self * (-1)

    def __mul__(self, f):
        return Lin((i, v * f) for i, v in self.items())

    __rmul__ = __mul__

    def __truediv__(self, f):
        return self * Q(1, f)


Z = Lin()
a = [Lin({i: 1}) for i in range(112)]
x, y, z, u, v, q, extra, k, d, V, o = a[:11]
g = y - x
t = x + z
r = x - z
v0 = v - extra
w = (x - u) / 2
W = (y - v) / 2
G = x - w
H = y - W
A = k - d
press = V * E2 + (A - V) * E3


def mult(start, band, fn):
    return Lin((start + j, fn(*node)) for j, node in enumerate(mesh[band]))


@cache
def fare(start, band, n):
    return mult(
        start, band, lambda r0, q0: edge_price(n, r0) + (arc(band, r0, q0) if band < 6 else 0)
    )


def cval(t, r):
    return (t + r) * m + (t - r) * cherry


def code(kind, n):
    return 22 + n if kind == "Z" else n


def level(kind):
    return delta if kind in "CN" else 0


lattice = 10**33 * 3**8 * 7**2


def integral(row):
    ans = []
    for idx, c in row.items():
        assert 0 <= idx < 112
        if c:
            assert lattice % c.denominator == 0, (idx, c)
            ans.append((idx, c.numerator * (lattice // c.denominator)))
    return ans


# Reconstruct a page: fixed nonnegative forms, disjunctions, and target.
def make(job):
    i, j, ty, st, way, special, left, right = job
    last = 18 if ty == "N" else 32
    unary = i == "T"
    wide = st in (8, 9)
    middle = st in (12, 13)
    spare = st in (last, last + 1)
    delayed = wide or middle or spare
    shut = st >= last + 2
    half = st in (6, 7) or delayed or shut
    lower = ty == "Z" and 14 <= st < last
    upper = ty == "N" and 14 <= st < last
    relay = st in (4, 5) or half or lower
    need = st not in (0, 2)
    digit = max(0, st - 14) % 6
    panel = digit if lower else 6
    quota = (st - 14) // 6 if lower else 0
    share = Q(1, 2) if half else 1
    third = st in (10, 11)
    factor = (
        1 if st in (2, 3, 5, 7) or (shut and st % 2) else Q(2, 5) if delayed and st % 2 else 0
    )
    adj = (i == "C") != (j == "C")
    nearC = (way == 0 and i == "C") or (way == 1 and j == "C")
    split = way == 2
    dual = relay and not half and "C" not in (i, j)
    pair = i == j == "C"
    typed = split and lower
    new = typed and left < 3 and right < 3
    rows = []
    choices = []

    def facts(*args):
        rows.extend(args)

    def eq(p):
        facts(p, -p)

    # Each option of a disjunction adds two signed forms, using zero for padding.
    def branch(*args):
        choices.append([b if isinstance(b, tuple) else (b, Z) for b in args])

    def higher(p, l0, l1):
        facts(p - l0, p - l1)
        branch(l0 - p, l1 - p)

    def cap(n, l0, l1, lim):
        higher(a[n], l0, l1)
        facts(lim - a[n])

    def pos(n, l0, lim):
        cap(n, Z, l0, lim)

    def small(n, l0, l1):
        higher(-a[n], -l0, -l1)
        facts(a[n])

    # Mesh interpolation: require every nonzero weight to lie on one side of each line.
    def declare(start, band, tt, rr, qq):
        def at(f):
            return mult(start, band, f)

        eq(at(lambda R, Q: 1) - tt)
        eq(at(lambda R, Q: R) - rr)
        eq(at(lambda R, Q: Q) - qq)
        for aa, bb, cc in grid[band]:
            branch(
                -at(lambda R, Q: int(aa * R + bb * Q + cc > 0)),
                -at(lambda R, Q: int(aa * R + bb * Q + cc < 0)),
            )

    facts(
        z,
        x - z,
        y - x,
        u,
        x - u,
        v,
        y - v,
        y,
        g - extra,
        v - extra,
        k - u,
        x - k,
        u + v - k,
        k - v0,
        u + v0 - k,
        d,
        k - d,
        z - d,
        V,
        A - V,
        V - u + z,
        V - v0 + z,
        o,
        u - o,
        v - o,
        d - o,
        u + v - d - o,
    )
    higher(extra, Z, v - x)
    branch(u - k, v - k, (G - k, H - k))
    branch(k - x, k - u - v, k - G, k - H)
    branch(d - k, d - z)
    branch(-V, u - z - V, v0 - z - V)
    branch(o - u, o - v, o - d, o - u - v + d)
    facts(q - t * lo(panel), t * hi(panel) - q)
    if not lower:
        eq(q)
    if ty == "N" and j == "C":
        small(11, z, v)
    if ty == "N" and i == "C":
        small(12, z, u)
    if upper:
        rise = r * breaks[digit]
        limit = r * breaks[digit + 1]
        pos(16, rise - A, x)
        pos(17, V - limit, x)
        if "C" in (i, j):
            pos(13, u - z, u)
        if i == "C":
            pos(14, v - z, v)
            small(18, rise, a[13])
            pos(20, a[18] - a[14], x)
        if j == "C":
            pos(15, v0 - z, x)
            small(19, rise, a[15])
            pos(21, a[19] - a[13], x)
    declare(48, panel, t, r, q)
    cost = z * (Q(23, 18) - B) + g * L + (z - d) * tau + extra * L
    if not unary:
        cost -= (k - u - v0 + o) * E + g * Q(".040")
    cost += (
        g * (level(j) + level(ty) - (s if i == "T" else d3 if i == "Z" else Q(".064")))
        + u * level(i)
        + v * level(j)
        - z * level(ty)
        + press * factor
    )
    cost -= fare(48, panel, code(ty, st))
    if upper:
        cost += a[16] * Q(".09") + a[17] * E
        if i == "C":
            cost += a[20] / 10
        if j == "C":
            cost += a[21] / 10
    discount = press if st == 11 else Z
    take = discount - r * Q(23, 4000)
    if unary:
        eq(u)
        eq(k - v0)
        eq(V - A)
        eq(o)
        facts(x * 10 - y * 3)
        if wide:
            facts(W * 8 - x * 5)
        if middle:
            facts(W * 5 - x * 2, x * 5 - W * 8)
        if spare:
            facts(x * 2 - W * 5)
        if shut:
            facts(-g)
            if j == "C":
                facts(W * 10 - x)
        if third:
            small(22, r / 2, A)
            facts(a[43] + r * Q(23, 4000))
            branch(a[43] + a[22] * Q(23, 2000) - discount / 3, (-g, a[43] - take))
        if relay or upper:
            pos(23, x - W, x)
            if j == "C":
                cap(24, a[23], v0, x)
        if upper:
            small(25, r * Q(13, 20), a[24 if j == "C" else 23])
        pos(26, g - z * 2 + q, y)
        small(27, x, a[26])
        if ty == "Z":
            pos(28, (z * 2 - g - q) * Q(3, 4) + (Z if j == "Z" else v / 2 + g / 4), y * 3)
        spread = lower and quota == 2 and j == "Z"
        if spread:
            cap(29, x - z * 2, z * 2 - x, mult(48, panel, lambda R, Q0: abs((3 * R - 1) / 2)))
            cap(30, g - z, z - g, y)
            cap(31, v - z, z - v, y)
            cap(32, q - z, z - q, mult(48, panel, lambda R, Q0: abs(Q0 - (1 - R) / 2)))
        money = lower and quota == 2 and j == "C"
        if money:
            near = t * (1 - hi(panel))
            far = t * (1 - lo(panel))
            small(33, x, H)
            cap(34, near, a[33], t)
            pos(35, a[34] - z, t)
            small(36, near, a[35])
            cap(37, far, a[33], t)
            pos(38, a[37] - z, t)
            small(39, far, a[38])
            pos(40, near - z, t)
            pos(41, far - z, t)
            small(42, a[36] - a[40], a[39] - a[41])
            pos(44, a[36] - W, t)
        if j != "C":
            band = way if j == "Z" else 6
            declare(78, band, y, v, g if j == "Z" else Z)
            if j == "Z":
                facts(g - y * lo(band), y * hi(band) - g)
            if j == ty == "N":
                facts(z - v * breaks[way])
                if way != 3:
                    facts(v * breaks[way + 1] - z)
        cost += x * m
        if ty == "Z":
            cost += H * (delta + (e if j == "C" else 0)) - a[28] * d3
        elif j == "C":
            cost += a[11] * Q(".09") + v * Q(".019")
        if third:
            cost += a[43]
        if upper:
            cost += a[25] * e
        if relay:
            cost += a[24 if j == "C" and not wide and not middle else 23] * (
                (e + (e3 if j == "C" else 0)) * share
            )
        if money:
            cost += a[42] * e + a[44] * e3
        if j == "C":
            cost += cval(y, v)
        else:
            age = (1 if half else 2) if relay else 0
            child = code(j, 14 + 6 * age + way if j == "Z" else 14 + way if ty == "N" else 4)
            cost += fare(78, band, child)
        cost += (
            a[27] * (Q(".045") if lower else Q(".040"))
            - ((a[29] + a[30] + a[31] + a[32]) / 3 if spread else y) * mu
        )
    else:
        if dual:
            if split:
                facts(x - (w - W) * 6, x - (W - w) * 6, x - g * 6)
            else:
                branch((w - W) * 6 - x, (W - w) * 6 - x, g * 6 - x)
        if not split:
            gate = (
                (w - W) * 20 - u * 9
                if i == "C" and adj
                else (w - W) * 20 + g + v * 9
                if j == "C" and adj
                else (w - W) * 2 - g
            )
            facts(-gate if way == 0 else gate)
        if ty == "Z":
            if i == "Z":
                small(23, g, u / 2)
                pos(24, u / 2 - g, u)
            pos(
                25,
                z
                - r / 2
                - q * Q(3, 4)
                - g
                - (a[24] if i == "Z" else Z)
                - (v / 2 + g if j == "Z" else Z),
                z,
            )
        if pair:
            cap(26, v - w, u - W, y)
            pos(27, a[26], y)
            small(28, u, v)
            small(29, a[28], a[27])
            if ty == "N":
                cap(30, a[12] - a[11], a[11] - a[12], z)
                small(31, o, u + v - k)
        if ty == "N" and adj:
            pos(30, a[12] - v if i == "C" else a[11] - u, z)
        if lower and (pair or nearC):
            cap(32, w, W, y)
            pos(33, x - a[32], x)
            small(34, o, a[33])
        target = v if i == "C" else u
        if nearC and adj:
            if i == "C":
                pos(35, u - W, u)
                small(36, H, a[35])
            else:
                pos(35, v - w, v)
                small(36, G, a[35])
        if upper and nearC:
            pos(37, x - (W if way == 1 else w), x)
            small(38, r * Q(13, 20), a[37])
        if adj and lower and nearC:
            facts((a[34] * 2 - target) * (1 if special else -1))
        if new:
            cap(39, w + (G / 10 if left == 2 else Z), W + (H / 10 if right == 2 else Z), y)
            if left < 2:
                pos(40, x - a[39] - G * (Q(3, 8) if left == 0 else Q(3, 5)), x)
            if right < 2:
                pos(41, x - a[39] + g - H * (Q(3, 8) if right == 0 else Q(3, 5)), y)
            width = (a[40] if left < 2 else Z) + (a[41] if right < 2 else Z)
            small(42, width * Q(13, 2000), o * (Q(3, 5) * E))
        for side, kind, role, foot, rem, dist, start, ch in [
            (0, i, left, x, u, d - v, 78, 43),
            (1, j, right, y, v, d - u, 85, 45),
        ]:
            if kind == "C":
                cost += cval(foot, rem)
                continue
            if typed:
                cap0 = 18 if kind == "N" else 32
                off = code(kind, [8, 12, cap0, cap0 + 2][role])
                on = off + 1
                ratio = 10
                gain = 1 if role == 3 else Q(2, 5)
            else:
                chosen = split or way == side
                tag = (
                    (6 if split or half else 4)
                    if chosen and relay
                    else 1
                    if (chosen and need) or nearC
                    else 0
                )
                off = code(kind, 10 if special else tag)
                on = code(kind, 11 if special else tag + (1 if tag >= 4 else 2))
                ratio = 10 if tag >= 4 else 2
                gain = 1
            declare(start, 6, foot, rem, Z)
            pos(ch, dist, d)
            active = a[ch + 1]
            extraPay = E2 * gain
            floor = (
                mult(start, 6, lambda R, Q0: min(edge_price(off, R), edge_price(on, R)))
                - a[ch] * extraPay
            )
            floor2 = mult(
                start,
                6,
                lambda R, Q0: min(edge_price(off, R), edge_price(on, R) - extraPay * R / ratio),
            )
            facts(rem - a[ch], active - floor, active - floor2)
            sign = dist * ratio - rem
            branch(
                (sign, active - fare(start, 6, off)),
                (-sign, active - fare(start, 6, on) + a[ch] * extraPay),
            )
            cost += active
        if ty == "Z":
            cost += (a[23] if i == "Z" else Z) * d3 - a[25] * d3
        if pair:
            cost += a[29] * (Q(".029") if ty == "N" else Q(".050"))
        if ty == "N" and "C" in (i, j):
            cost += a[30] * Q(".09")
        if pair and ty == "N":
            cost += o * Q(".015") + a[31] * Q(".045")
        if pair and lower:
            cost += a[34] * Q(".019")
        if third:
            cost += take
        rate = 0 if not need else e if upper else delta + e * quota / 2 if lower else D0 * share
        loss = g * ((e + (0 if j == "C" else e3)) * share) if relay else Z
        cost -= (
            (w * rate + W * rate + loss) / 2
            if split
            else w * rate
            if way == 0
            else W * rate + loss
        )
        if nearC:
            if adj:
                cost += a[36] * ((2 if ty == "Z" else Q(".54")) * e)
            if relay:
                cost += (G if way == 0 else H) * (e * share)
            if upper:
                cost += a[38] * e
        if special:
            cost += target * Q(23, 4000)
        if new:
            cost += a[42]
        cost -= y * mu
    assert len(rows) <= 128 and len(choices) < 240
    return (
        integral(cost),
        [integral(f) for f in rows],
        [[(integral(f), integral(g)) for f, g in j] for j in choices],
    )


# Read jobs and proof trees in the literal syntax of this edition only.
cert_re = re.compile(
    r"def tray(\d+) : List Job := \[(.*?)\]\s*private def wire\1 : List Chart := \[(.*?)\]\s*theorem proved\1 : Done tray\1 := by\s*apply covered \(t := wire\1\)\s*decide \+kernel",
    re.S,
)
job_re = re.compile(
    r"⟨⟨\.([TCNZ]), \.([CNZ]), \.([NZ]), (\d+)⟩, (\d+), (true|false), (\d+), (\d+)⟩"
)
chart_re = re.compile(r"\.split|\.done|0x[0-9a-f]+|\d+")


def chart_reader(s):
    tok = iter(chart_re.findall(s))

    def read(t):
        if t == ".done":
            return int(next(tok)), int(next(tok), 0)
        assert t == ".split", t
        j = int(next(tok))
        return (j,) + tuple(read(next(tok)) for _ in range(4))

    for item in tok:
        yield read(item)


def entries():
    count = 0
    for i in range(176):
        src = inp(P / "Fan" / f"Batch{i:03}.lean")
        tr = cert_re.findall(src)
        assert tr and len(tr) == src.count("private def wire"), (i, len(tr))
        assert [int(n) for n in re.findall(r"\btray(\d+)\b", src.rsplit("def part", 1)[1])] == [
            int(n) for n, _, _ in tr
        ]
        for n, jobs0, charts in tr:
            assert count == int(n)
            parsed = job_re.findall(jobs0)
            assert len(parsed) == jobs0.count("⟨⟨")
            for job, chart in zip(parsed, chart_reader(charts), strict=True):
                a0, b, c, d1, t, s, left, right = job
                yield (
                    i,
                    int(n),
                    (a0, b, c, int(d1), int(t), s == "true", int(left), int(right)),
                    chart,
                )
                count += 1
    end = inp(P / "Fan/End.lean")
    assert list(
        map(
            int,
            re.findall(
                r"\bpart(\d+)\b",
                end.partition("def completed")[2].partition("theorem okcompleted")[0],
            ),
        )
    ) == list(range(176))


# Only branches selected by the current path supply optional rows.
class Validator:
    def __init__(self, job, idx):
        self.target, self.rows, self.choices = make(job)
        self.job = job
        self.idx = idx
        self.maxbase = len(self.rows)
        self.maxclauses = len(self.choices)
        self.leaves = 0
        self.splits = 0
        self.maxdepth = 0
        self.maxtaps = 0
        self.maxbit = 0
        self.tests = 0
        self.taps = 0
        self.maxcol = 0
        self.check_bad = False

    def verify(self, t, depth=0):
        self.maxdepth = max(depth, self.maxdepth)
        if len(t) == 2:
            self.leaves += 1
            f, code = t
            assert 0 < f < (1 << 232)
            used = []
            # Each 243-bit block gives an 11-bit row index and a 232-bit multiplier.
            while code:
                i = code & 2047
                code >>= 11
                n = code & ((1 << 232) - 1)
                code >>= 232
                assert n > 0
                if i < 128:
                    row = self.rows[i]
                else:
                    row = self.active[i]
                used.append((n, row))
                self.maxbit = max(self.maxbit, n.bit_length())
            assert len(used) <= 48
            self.maxtaps = max(self.maxtaps, len(used))
            self.taps += len(used)

            # Require zero residual on the first 48 coordinates. The other 64 are nonnegative.
            def failure(entries):
                diff = [0] * 112
                for i, v in self.target:
                    diff[i] = v * f
                for n, row in entries:
                    for i, v in row:
                        diff[i] -= n * v
                return [(j, n) for j, n in enumerate(diff) if n < 0 or (j < 48 and n)]

            bad = failure(used)
            assert not bad, (self.job, self.idx, depth, f, bad[:8])
            # Negative control on an in-memory copy of the first occupied leaf.
            if self.idx == 0 and not self.check_bad:
                assert used
                damaged = [(used[0][0] + 1, used[0][1])] + used[1:]
                assert failure(damaged)
                self.check_bad = True
            return
        self.splits += 1
        j = t[0]
        branch = self.choices[j]
        assert 2 <= len(branch) <= 4
        for k, sub in enumerate(t[1:]):
            if k >= len(branch):
                assert sub == (0, 0), sub
            else:
                loc = 128 + 8 * j + 2 * k
                old = self.active.copy()
                self.active[loc], self.active[loc + 1] = branch[k]
                self.verify(sub, depth + 1)
                self.active = old

    def run(self, chart):
        self.active = {}
        self.verify(chart)
        assert self.idx or self.check_bad


def main():
    total = collections.Counter()
    peaks = collections.Counter()
    tags = collections.Counter()
    digest = hashlib.sha256()
    trays = set()
    checks = 0
    for idx, (expected, (i, n, job, chart)) in enumerate(zip(jobs(), entries(), strict=True)):
        assert job == expected, (idx, job, expected)
        obj = Validator(job, idx)
        obj.run(chart)
        digest.update((str(job) + "\n").encode())
        trays.add(n)
        total.update(jobs=1, splits=obj.splits, leaves=obj.leaves, multipliers=obj.taps)
        for k in ("maxdepth", "maxtaps", "maxbit", "maxbase", "maxclauses"):
            peaks[k] = max(peaks[k], getattr(obj, k))
        tags["".join(job[:3])] += 1
        checks += obj.check_bad
    assert checks == 1
    assert (
        digest.hexdigest() == "dc299e296bbd496396f4548e18b8f8e802562e9ea2303a98c32e64e41d8fd57f"
    )
    assert total == dict(jobs=2300, splits=77739, leaves=86318, multipliers=2014100)
    assert len(trays) == 574
    print(
        json.dumps(
            dict(
                batch_files=176,
                subtables=len(trays),
                tasks=total,
                mesh_counts=list(map(len, mesh)),
                maxima=peaks,
                by_role=tags,
                strict_gap=str(final_gap),
                damaged_multiplier_rejected=True,
                ordered_jobs_sha256=digest.hexdigest(),
            ),
            indent=2,
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()
