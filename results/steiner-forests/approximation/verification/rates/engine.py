"""Check continuous normalized prices without any optimization library.
All scalar variables are stored in units T=10^11 (0.53 means 53000000000).
"""

import json
import sys
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from pathlib import Path

T = 10**11
cases = "AHLXN"
END = object()
if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def distinct(items):
    data = dict(items)
    if len(data) != len(items):
        raise ValueError("duplicate configuration key")
    return data


def up(a, b=T):
    return -((-a) // b)


def floor(a, b=T):
    return a // b


def isint(t):
    return type(t) == int


# profile menus are finite, mixtures permitted.
class Config:
    def __init__(self, path):
        src = (
            json.loads(Path(path).read_text(encoding="ascii"), object_pairs_hook=distinct)
            if type(path) != dict
            else path
        )
        names = "a w C K o b3 d b Q t beta r R mu floorv z lam vmax menus".split()
        assert type(src) is dict and set(src) == set(names), "configuration fields"
        assert type(src["menus"]) is dict and set(src["menus"]) == set("npc"), "plan lists"
        self.__dict__.update(src)
        for name in (
            "a",
            "w",
            "C",
            "K",
            "o",
            "b3",
            "d",
            "b",
            "Q",
            "t",
            "beta",
            "r",
            "R",
            "mu",
            "floorv",
            "z",
            "lam",
            "vmax",
        ):
            assert isint(getattr(self, name)), name
        assert self.C == self.w + T and self.b == T - self.b3 - 10**6
        assert self.R == self.r + self.mu < T * 2 and T < self.r < self.R and self.floorv > 0
        assert self.Q + self.o + self.beta == T and min(self.Q, self.beta, self.o, self.K) > 0
        assert 0 < self.lam < 2 * T and self.w > 0 and self.r - T > self.a > 2 * self.K
        assert self.C > max(T, 2 * self.o) and self.b > self.o and self.b3 > 0
        assert 0 < self.d <= self.o and 0 < self.t <= self.o
        assert self.vmax >= T and self.vmax <= 2 * T
        k = 1 - F(self.z, T) ** 2
        self.p0 = k * T / self.a
        assert self.p0 * F(self.R, T) < min(1, 2 * self.p0)
        assert 0 < self.p0 < 1 and 2 * (1 - k) / self.p0 - 2 >= F(self.w, T)
        for mode in "npc":
            ls = self.menus[mode]
            assert type(ls) is list and all(type(row) is list and len(row) == 5 for row in ls)
            assert [0, 0, 0, 0, 0] in ls
            for c, x, y, z, U in ls:
                assert all(map(isint, (c, x, y, z, U)))
                assert -self.a <= 2 * c and c <= self.K and min(x, y, z, U) >= 0 and z <= y
                assert (
                    x + y <= self.o and z + self.t <= self.o and z * T <= self.r * self.floorv
                )
                assert 10 * U <= self.a + c and 6 * U <= self.a - c and 8 * U <= self.a + 2 * c
                if mode == "n":
                    assert c >= 0 and y == 0
                if mode != "c":
                    assert z == U == 0
        self.plans = [tuple(t) for mode in "npc" for t in self.menus[mode]]
        self.pri = [tuple(t) for mode in "pc" for t in self.menus[mode]]
        self.normal = [tuple(t) for t in self.menus["n"]]

    @lru_cache(maxsize=131072)
    def mixcost(self, h, cat, part):
        # part=0,1,2 for the covered fraction 0,1/2,1.
        if cat == 0:
            return max(
                up(2 * T * max(0, c), 3) + (h - T) * x + h * y for c, x, y, z, U in self.plans
            )
        # Part of the two-position payment survives the receipts.
        return max(
            up((2 - part) * (T * max(0, c) + (h * y if cat == 1 else 0)), 2) + (h - T) * x
            for c, x, y, z, U in self.plans
        )

    @lru_cache(maxsize=131072)
    def fcost(self, h, j, d):
        return max(up(c * d, 2) + (h - j * T) * x for c, x, y, z, U in self.normal)

    @lru_cache(maxsize=262144)
    def pcost(self, h, f, q2, closed, chosen):
        # q2 is twice the multiple fraction in units T. Return T^2.
        affected = 0 if chosen else T if closed else min(q2, 2 * f) - f
        plus = max(0, q2 - T - f)
        base = 2 * h - T - plus
        return up(
            max(
                T * c
                + (2 * (h - T) - q2) * x
                + base * (y - z)
                + (0 if chosen else 2 * h * z)
                + 2 * affected * U
                for c, x, y, z, U in self.pri
            ),
            2,
        )

    @lru_cache(maxsize=32768)
    def mix(self, h, l, pr):
        # Each key is (width above two, m, j, e). Amounts have units 1/T^2.
        x = {}
        for m in range(3):
            current = up(self.a * T * (4 + m), 6)
            for e in range(1 + (m < 2)):
                for j in range(m + 1):
                    free = 2 - e - j
                    credit = self.b3 * l if e or m == 2 or (m == 1 and pr) else 0
                    base = current - self.b * l
                    for many in [0, 1]:
                        part = 0 if many or not j else 2 if j == 1 else 1
                        per = up((2 - part) * self.K * T, 2)
                        extra = [0]
                        if e:
                            extra.append(self.mixcost(h, 0, 0) - floor(2 * self.K * T, 3))
                        if j:
                            extra.append(
                                self.mixcost(h, 2 if pr else 1, part)
                                - floor((2 - part) * self.K * T, 2)
                            )
                        if free:
                            extra.append(h * self.d)
                        due = (
                            -credit
                            - free * self.d * T
                            + j * per
                            + max(0, base + up(2 * e * self.K * T, 3) + max(extra))
                        )
                        x[(many, m, j, e)] = due
        return x


def tables(C):
    # Closed checking boxes, in stream order. The lookup resolves shared endpoints.
    return [
        (1, 0, C.r, 0, T),
        (0, 0, C.r, T, T),
        (2, C.r, C.R, T, T),
        (3, C.R, C.R, T, T),
        (4, C.r, C.r, 0, T),
        (5, C.r, C.R, T, T),
    ]


def cut(box, code):
    k, l, h, a, d = box
    if code == "s":
        assert h - l >= 2
        b = (l + h) // 2
        return (k, l, b, a, d), (k, b, h, a, d)
    assert code == "f" and d - a >= 2
    b = (a + d) // 2
    return (k, l, h, a, b), (k, l, h, b, d)


def triggers(C, box, act):
    k, l, h, a, d = box
    return act and k == 1


def menu(C, case, box, act):
    if box[0] in (2, 3, 4, 5):
        return ()
    if box[0] == 0:
        return ("n",)
    return ("c" if act and case == "A" else "p", "p")


def knobs(C, box, act):
    kind, l, h, a, d = box
    pr = kind in (1, 4)
    capped = kind >= 2
    assert not act or triggers(C, box, act)
    for key in ("g", "D", "N"):
        yield (key, ()), ((0 if key == "g" else C.Q),) * 2 if capped else (0, 2 * T)
    for case in cases:
        if kind == 2 and case not in "AH":
            continue
        if kind == 2:
            vv = C.floorv, C.floorv
        elif capped:
            vv = 0, 0
        else:
            vv = (C.floorv if not pr and case in "AH" else 0, C.vmax)
        yield (case, "v"), vv
        yield (case, "t"), (0, C.vmax if pr and not capped else 0)
        if pr and not capped and case in "AHL":
            dx = max(0, l - d)
            for sh, qa, qb in product(
                (0, 1), (0, 1) if case == "A" else (0,), (0, 1) if dx > 0 else (0,)
            ):
                if dx:
                    yield (case, "len", sh, qa, qb), (0, C.beta + (1 - sh) * C.t)
                if sh:
                    yield (case, "on", sh, qa, qb), (0, C.t)


def margins(C, box, act, A, plan):
    # Money generally uses squared scale. Adjust the scale for terms involving fractions.
    kind, l, h, a, d = box
    pr = kind in (1, 4)
    g, D, N = [A[(key, ())] for key in ("g", "D", "N")]
    r = C.r
    K = C.K
    w = T * C.w
    slope = C.lam
    bins = C.mix(h, l, pr)
    mixbig = max(v0 for (many, *_), v0 in bins.items() if many)
    mixpair = max(v0 for (many, *_), v0 in bins.items() if not many)
    for case in cases:
        if kind == 2 and case not in "AH":
            continue
        sell = case == "A"
        hit = case in "HX"
        ok = case in "AHL"
        idle = case in "LN"
        tax = D if ok else N
        loan = slope * tax if idle else 0
        grant = T * (g + D) if sell else 0
        bonus = slope * (g + D if hit else g) if case in "HL" else 0
        fee = up(d * C.floorv * C.mu) if act and sell else 0
        pay = g * T + fee if sell else 0
        grant = grant + fee
        v, t = A[case, "v"], A[case, "t"]
        yield case + ".reserve", T * (v - t)
        dx = max(0, l - d) if ok and pr and kind == 1 else 0
        # Use both limits of each aggregate cap, with the same public response.
        bundle = pr and ok and kind == 1
        qc = (0, 1) if sell and bundle else (0,)
        lc = (0, 1) if dx else (0,)
        sx = (0, 1) if bundle else (1,)
        for sh, qa, qb in product(sx, qc, lc):
            k0 = case + "%d%d%d" % (sh, qa, qb)
            ell = A.get((case, "len", sh, qa, qb), 0)
            b0 = A.get((case, "on", sh, qa, qb), 0)
            own = (
                C.Q * ((0 if qa else T - l) if bundle else max(0, T - l))
                if sell
                else C.Q * T - T * tax
                if hit
                else 0
            )
            # For an alerted nonpriority row above r the whole possible loss
            # between r and the upper end of the interval is funded by its sender.
            y0 = (r - h) * v - own - pay - (0 if qb else T - dx) * ell - (T + d) * b0
            if kind == 2:
                y0 = y0 + (h - r) * C.floorv
            yield k0 + ".single", y0
            first = C.Q * (2 * T if qa else l) if sell else 0
            other = C.Q * ((T if qa else l) if bundle else min(T, l)) if sell else 0
            plus = (2 * T if qb else dx) * ell
            base = w + plus - pay + (T - d) * b0 - h * v
            yield k0 + ".through", base + first
            yield k0 + ".detour", base + other + 2 * (C.o - C.t) * T
            yield (
                k0 + ".big",
                w
                + C.C * T
                - pay
                - h * v
                - d * b0
                + (C.Q * l if sell and bundle and not qa else 0)
                + (dx * ell if bundle and not qb else 0),
            )
        if ok:
            H = (l - T) * T + (r - h) * v + bonus
            B = w + l * T - h * v + bonus
            mm = menu(C, case, box, act) or ("zero",)
            for j, mode in enumerate(mm):
                c, cx, x, y = plan.get((case, j), (0, 0, 0, 0))
                # c positive part may be over-paid using a convex sum
                yield case + str(j) + ".receive", r * v - T * cx - C.R * y
                # c can have either sign, so take both endpoints
                for f, s0 in product(set((a, d)), set((l, h))):
                    if j == 0:
                        yield (
                            case + ".lastH",
                            (s0 - T) * T
                            + (r - s0) * v
                            + bonus
                            - (s0 - T) * x
                            + f * c
                            - C.a * T,
                        )
                    yield (
                        case + ".lastB",
                        w + s0 * (T - v) + bonus - (s0 - 2 * T) * x + T * y + f * c - C.a * T,
                    )
            for j, cost in enumerate((H, B), 1):
                yield case + ".three", cost - up(2 * C.a * T, 3) - C.d * (h - j * T)
                yield case + ".nonpriority", cost - up(C.a * T, 2) - C.fcost(h, j, d)
            for f in set([a, d]):
                for chosen in (0, 1):
                    for q2 in set((0, T + f, 2 * T, 2 * f)):
                        target = up(C.a * (T + f), 4) + C.pcost(h, f, q2, kind == 3, chosen)
                        yield (
                            case + ".sh" + str(chosen),
                            (2 * T - q2) * H + q2 * B - 2 * T * target,
                        )
        X = w + (floor(r, 3) - h) * v + ((r * (T - d)) // T - floor(r, 3)) * t
        # Evaluate w-sv+r((v-t)/3+(1-f)t).
        big = w + C.C * T - h * v - up(r * d) * t
        yield case + ".pair", X - loan - mixpair
        yield case + ".many", big - loan - mixbig
        yield case + ".unknown", X - loan - grant + (T - C.Q) * T
        yield (
            case + ".unknownZ",
            big
            - loan
            - grant
            - K * T
            + min((T - C.Q) * T, (T - C.o) * max(0, l - up(C.R * d)) if pr else 0),
        )
        three = w + C.C * T + (floor(r, 3) - h) * v - loan
        for m in range(4):
            due = up(m * K * T, 3)
            yield (
                case + ".triple",
                three
                - due
                - max(
                    -max(0, 2 - m) * C.d * T,
                    up(C.a * T * (m + 6), 9)
                    + (up(2 * K * T, 3) if m < 3 else 0)
                    - (C.b - C.o) * l,
                ),
            )
            if m < 3:
                yield case + ".tripleU", three - due - grant + (T - C.Q) * T
        for edges, n, rho in ((4, 3, 0), (4, 4, floor(r, 3)), (5, 5, 0)):
            val = w + (edges - 2) * T * C.C + (rho - h) * v - loan
            yield case + ".large", val - n * K * T - max(0, C.a * T - (C.b - C.o) * l)
            yield case + ".largeU", val - (n - 1) * K * T - grant - rho * v


def check(C, box, act, knums, plists, prnt=False):
    assert isint(act) and act in (0, 1), "nonintegral switch"
    assert type(knums) is list and type(plists) is list, "invalid leaf vectors"
    nm = list(knobs(C, box, act))
    assert len(nm) == len(knums)
    A = {}
    for (key, (lo, hi)), v in zip(nm, knums):
        assert isint(v) and lo <= v <= hi, (key, lo, hi, v)
        A[key] = v
    plan = {}
    ans = iter(plists)
    for case in "AHL":
        for j, mode in enumerate(menu(C, case, box, act)):
            pairs = next(ans)
            assert type(pairs) is list and all(
                type(pair) is list and len(pair) == 2 for pair in pairs
            )
            assert 1 <= len(pairs) <= 8 and all(
                isint(i) and isint(q) and 0 <= i < len(C.menus[mode]) and 0 < q <= T
                for i, q in pairs
            )
            assert sum(q for i, q in pairs) == T, "mixture mass"
            # Averages are not rounded. Scale all response numbers by T for the extra precision.
            c, x, y = [sum(C.menus[mode][i][z] * q for i, q in pairs) for z in range(3)]
            pos = sum(max(0, C.menus[mode][i][0]) * q for i, q in pairs)
            plan[case, j] = (c, pos, x, y)
    assert next(ans, END) is END, "unused mixture"
    # Only the terms independent of plan mixtures survive this first pass.
    y0 = {i: tuple(z // T for z in t) for i, t in plan.items()}
    vals = list(margins(C, box, act, A, y0))
    # Direct numerators of exact mixed amounts for the rows depending on the plans.
    fixed = []
    for key, val in vals:
        if key.endswith((".receive", ".lastB", ".lastH")):
            continue
        fixed.append((key, val))
    l, h, a, d = box[1:]
    g, D = (A[t, ()] for t in ("g", "D"))
    for case in "AHL":
        benefit = 0 if case == "A" else C.lam * (g + D if case == "H" else g)
        if (case, "v") not in A:
            continue
        v = A[case, "v"]
        H = (l - T) * T + (C.r - h) * v + benefit
        B = T * C.w + l * T - h * v + benefit
        mm = menu(C, case, box, act) or ("zero",)
        for j, _ in enumerate(mm):
            c, cx, x, y = plan.get((case, j), (0, 0, 0, 0))
            fixed.append((case + ".cr", C.r * v * T - T * cx - C.R * y))
            for f, s0 in product(set((a, d)), set((l, h))):
                A0 = (s0 - T) * T + (C.r - s0) * v + benefit
                B0 = T * C.w + s0 * (T - v) + benefit
                if not j:
                    fixed.append((case + ".LH", A0 * T - (s0 - T) * x + f * c - C.a * T * T))
                fixed.append(
                    (case + ".LB", B0 * T - (s0 - 2 * T) * x + T * y + f * c - C.a * T * T)
                )
    assert all(isint(t) for k, t in fixed)
    if prnt:
        print(box, sorted((t, k) for k, t in fixed)[:4], flush=True)
    for name, val in fixed:
        if val < 0:
            raise ValueError((box, act, name, val))
    return len(fixed)


def leaf(row):
    result = json.loads(row)
    assert type(result) is list and len(result) == 3, "invalid leaf record"
    return result


def stream(cert):
    """Read two fields per record. Require consecutive canonical IDs and a final LF."""
    with Path(cert).open("rb") as src:
        for index, line in enumerate(src, 1):
            assert line.endswith(b"\n") and line.count(b"\t") == 1 and b"\r" not in line, (
                "record format"
            )
            key, payload = line[:-1].split(b"\t")
            assert key == str(index).encode("ascii"), "node ID"
            assert payload, "empty node"
            yield payload.decode("ascii")


def verify(config, cert):
    C = Config(config)
    nt = Counter()
    nr = 0

    def walk(nodes, b, k):
        nonlocal nr
        ent = next(nodes, END)
        assert ent is not END, "missing child"
        assert k <= 90
        if type(ent) == str:
            for child in cut(b, ent):
                walk(nodes, child, k + 1)
        else:
            assert type(ent) == list and len(ent) == 3 and isint(ent[0]) and ent[0] in (0, 1), (
                "invalid leaf switch"
            )
            nr += check(C, b, *ent)
            nt[b[0]] += 1

    nodes = (row if row in ("s", "f") else leaf(row) for row in stream(cert))
    for b in tables(C):
        walk(nodes, b, 0)
    assert next(nodes, END) is END, "trailing data"
    print("PASS", C.r, "/", T, dict(nt), nr, "tests")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions required")
    path = Path(__file__).resolve().parent
    verify(*(sys.argv[1:] or (path / "config.json", path / "tree.tsv")))
