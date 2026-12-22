"""Check the row inequalities with exact integers. See the tag key in README.md.
This file never imports engine, quote, descent or a search package.
"""

import json
from collections import Counter
from fractions import Fraction as Fr
from functools import lru_cache
from hashlib import sha256
from itertools import product
from pathlib import Path

if not __debug__:
    raise RuntimeError("assertions required")
base = Path(__file__).resolve().parents[1]
S = 10**11
SS = S * S
S3 = SS * S


def bind(file, h):
    assert sha256((base / file).read_bytes()).hexdigest() == h, file


bind("config.json", "ee194f6fc7e535694a8bcbf1ca1214d27fc54ab303fbd3a46586bbbd8fcac3ef")
bind("tree.tsv", "dddab4ac05f5fd9032887756f7faf8bd8ceb0356c20da41287275569c97b2c58")
cfg = json.loads((base / "config.json").read_text())


def ints(seq):
    return all(type(x) is int for x in seq)


r, R, mu, w, C, a, K, Q, o, beta, b3, b, d, ts, lam, bv, vm, zg = (
    cfg[x] for x in "r R mu w C a K Q o beta b3 b d t lam floorv vmax z".split()
)
assert ints([r, R, mu, w, C, a, K, Q, o, beta, b3, b, d, ts, lam, bv, vm, zg])
assert r * 20000 == 33567 * S and 10 * vm == 13 * S and r + mu == R and S < r < R < 2 * S
assert a < r - S and 0 < 2 * K < a and C == w + S and C >= max(2 * o, S)
assert min(d, ts, Q, beta, b3, bv) > 0 and max(d, ts) <= o < b and b + b3 + S // 10**5 == S
assert beta + Q + o == S and 0 < lam <= 2 * S and bv <= vm
menus = {k: tuple(map(tuple, arr)) for k, arr in cfg["menus"].items()}
allplans = menus["n"] + menus["p"] + menus["c"]
pc = menus["p"] + menus["c"]
nmenu = menus["n"]
zero_plan = (0, 0, 0, 0, 0)


def feasible(k, plan, scale=1):
    # scale=1 for plan units S, scale=S for exact convex mixtures in SS.
    c, x, y, z, u = plan
    assert min(x, y, z, u) >= 0
    assert -a * scale <= 2 * c and c <= K * scale
    assert x + y <= o * scale and z <= min(y, (o - ts) * scale) and z * S <= r * bv * scale
    assert 10 * u <= a * scale + c and 6 * u <= a * scale - c and 8 * u <= a * scale + 2 * c
    if k == "n":
        assert c >= 0 and y == z == u == 0
    if k == "p":
        assert z == u == 0


for key in "npc":
    assert zero_plan in menus[key]
    for plan in menus[key]:
        assert ints(plan)
        feasible(key, plan)
roots = [
    (1, 0, r, 0, S),
    (0, 0, r, S, S),
    (2, r, R, S, S),
    (3, R, R, S, S),
    (4, r, r, 0, S),
    (5, r, R, S, S),
]


def read():
    stack = [(box, 0, "") for box in reversed(roots)]
    leaves = 0
    for line, record in enumerate((base / "tree.tsv").read_text("ascii").splitlines(), 1):
        index, row = record.split("\t")
        assert index == str(line)
        (k, l, h, fa, fb), level, route = stack.pop()
        if row in ("s", "f"):
            index = 1 if row == "s" else 3
            dom = [k, l, h, fa, fb]
            mid = (dom[index] + dom[index + 1]) // 2
            assert dom[index] < mid < dom[index + 1]
            left = dom.copy()
            left[index + 1] = mid
            right = dom.copy()
            right[index] = mid
            stack.extend(
                [(tuple(right), level + 1, route + "R"), (tuple(left), level + 1, route + "L")]
            )
            continue
        flag, vals, bags = json.loads(row)
        assert type(flag) is int and flag in (0, 1) and (not flag or k == 1)
        assert ints(vals) and len(vals) > 3
        leaves += 1
        yield line, (k, l, h, fa, fb), level, route, flag, vals, bags
    assert not stack and line == 2 * leaves - len(roots)


def parse(box, flag, vals, bags):
    k, l, h, fa, fb = box
    g, D, N = vals[:3]
    if k >= 2:
        assert (g, D, N) == (0, Q, Q)
    assert min(g, D, N) >= 0 and max(g, D, N) <= S
    nums = iter(vals[3:])
    raw = iter(bags)
    actions = {}
    for mode in "AH" if k == 2 else "AHLXN":
        v, t = next(nums), next(nums)
        assert 0 <= t <= v <= vm
        if k != 1:
            assert t == 0
        if k == 0 and mode in "AH":
            assert v >= bv
        if k == 2:
            assert v == bv
        if k > 2:
            assert v == 0
        eligible = mode in "AHL"
        flex = k == 1 and eligible
        pairs = {}
        prices = flex and l > fb
        for chi, u0, u1 in product(
            (0, 1) if flex else (1,),
            (0, 1) if flex and mode == "A" else (0,),
            (0, 1) if prices else (0,),
        ):
            ell = next(nums) if prices else 0
            sigma = next(nums) if chi and flex else 0
            assert 0 <= ell <= beta + (1 - chi) * ts and 0 <= sigma <= chi * ts
            pairs[chi, u0, u1] = ell, sigma
        mixes = []
        if eligible:
            chosen = (
                ("n",)
                if k == 0
                else (("c" if mode == "A" and flag else "p"), "p")
                if k == 1
                else ()
            )
            if not chosen:
                mixes.append(("fixed", zero_plan, 0, 0))
            for label in chosen:
                mixture = next(raw)
                assert 1 <= len(mixture) <= 8
                assert all(
                    ints(pair) and 0 <= pair[0] < len(menus[label]) and 0 < pair[1] <= S
                    for pair in mixture
                )
                assert sum(z for _, z in mixture) == S
                pnts = [(menus[label][i], z) for i, z in mixture]
                avg = tuple(sum(plan[j] * z for plan, z in pnts) for j in range(5))
                feasible(label, avg, S)
                pos = sum(max(0, plan[0]) * z for plan, z in pnts)
                assert pos >= max(avg[0], 0)
                mixes.append((label, avg, pos, len(mixture)))
        actions[mode] = (v, t, pairs, mixes)
    assert next(nums, None) is None and next(raw, None) is None
    return g, D, N, actions


count = Counter()
zeros = Counter()
bands = Counter()
lowest = {}
misc = Counter()


def check(tag, gap, den):
    if gap < 0:
        raise AssertionError((tag, Fr(gap, den), loc))
    count[tag] += 1
    if gap == 0:
        zeros[tag] += 1
    if tag not in lowest or gap * lowest[tag][1] < den * lowest[tag][0]:
        lowest[tag] = gap, den, loc


@lru_cache(maxsize=8192)
def maxima43(s, f, special):
    # Max over EVERY p,c vertex. Use q=0,f,(1+f)/2,1 and the closed forms of both hinges.
    data = []
    for j, twice, affected, Z2 in [
        (0, 0, -f, 0),
        (1, 2 * f, f, 0),
        (2, S + f, f, 0),
        (3, 2 * S, f, S - f),
    ]:
        assert Z2 == max(0, twice - S - f) and affected == min(twice, 2 * f) - f
        if special:
            affected = S
        # Four times S^2 times RHS. Check both b-prime cases in one scan.
        cap0 = cap1 = -100 * SS
        for c, x, y, z, u in pc:
            normal = (
                a * (S + f)
                + 2 * S * c
                + 2 * (2 * s - 2 * S - twice) * x
                + 2 * (2 * s - S - Z2) * (y - z)
            )
            cap0 = max(cap0, normal)
            cap1 = max(cap1, normal + 4 * (s * z + u * affected))
        data.append((j, twice, cap0, cap1))
    return data


@lru_cache(maxsize=8192)
def maxima44(s, pr):
    # Units 6 S^2, no floors or ceilings. Keep signed (s-1)x.
    ge = max(
        4 * S * (max(c, 0) - K) + 6 * (s - S) * x + 6 * s * y for c, x, y, z, u in allplans
    )
    gj = [
        max(
            3 * (2 - q2) * (S * (max(c, 0) - K) + (0 if pr else s * y)) + 6 * (s - S) * x
            for c, x, y, z, u in allplans
        )
        for q2 in range(3)
    ]
    result = []
    for m, j, e in product(range(3), range(3), range(2)):
        if j > m or (m == 2 and e):
            continue
        free = 2 - j - e
        Am = b3 if e or m == 2 or (m == 1 and pr) else 0
        common = -6 * Am * s - 6 * free * d * S
        request = a * S * (m + 4) + 4 * e * K * S - 6 * b * s

        def rhs(q2):
            top = max(0, 6 * s * d if free else 0, ge if e else 0, gj[q2] if j else 0)
            return common + 3 * j * (2 - q2) * K * S + max(0, request + top)

        twoq = 0 if not j else 2 if j == 1 else 1
        assert twoq * j <= 2
        result.append((m, j, e, rhs(twoq), rhs(0)))
    assert len(result) == 9
    return result


@lru_cache(maxsize=8192)
def nonpriority(s, f, j):
    return max(a * S + f * c + 2 * (s - j * S) * x for c, x, y, z, u in nmenu)


def point(k, s, f, mode, flag, g, D, N, v, t, pairs, mixes):
    pr = k in (1, 4)
    eligible = mode in "AHL"
    flex = eligible and k == 1
    A = mode == "A"
    # P,E0 ordinary amounts are scaled by S^2. Pi,G,Theta are scaled by S^3.
    P = {"A": 0, "H": lam * (g + D), "L": lam * g, "X": 0, "N": 0}[mode]
    E0 = lam * (D if mode == "L" else N if mode == "N" else 0)
    theta = mu * bv * f if (flag and A) else 0
    Pi = g * SS + theta if A else 0
    G = (g + D) * SS + theta if A else 0
    dp = max(0, s - f) if flex else 0
    # An absent A1=1 column on a straddling box is extended by the A1=0 witness with ell=0.
    for chi, u0, u1 in product(
        (0, 1) if flex else (1,), (0, 1) if flex and A else (0,), (0, 1) if dp else (0,)
    ):
        if (chi, u0, u1) not in pairs:
            assert u1 and u1 == 1
            ell, sig = pairs[chi, u0, 0]
            assert not ell
            misc["zero-length copied minimum"] += 1
        else:
            ell, sig = pairs[chi, u0, u1]
        assert dp or ell == 0
        if flex and A:
            F, qt, qb, qn = (
                (0, 2 * Q * S, Q * S, 0) if u0 else (Q * (S - s), Q * s, Q * s, Q * s)
            )
        elif A:
            F, qt, qb, qn = Q * max(0, S - s), Q * s, Q * min(s, S), 0
        elif mode in "HX":
            F, qt, qb, qn = (Q - (D if mode == "H" else N)) * S, 0, 0, 0
        else:
            F = qt = qb = qn = 0
        lf, lt, lb, ln = (
            (0, 2 * ell * S, 2 * ell * S, 0)
            if u1
            else (ell * (S - dp), ell * dp, ell * dp, ell * dp)
        )
        first = (r - s) * v + ((s - r) * bv if k == 2 else 0)
        check("40S", (first - F - lf - (S + f) * sig) * S - Pi, S3)
        check("40T", (w * S + qt + lt + (S - f) * sig - s * v) * S - Pi, S3)
        check("40B", (w * S + qb + lb + 2 * (o - ts) * S + (S - f) * sig - s * v) * S - Pi, S3)
        check("40N", ((w + C) * S + qn + ln - s * v - f * sig) * S - Pi, S3)
        misc["both minima active"] += int(flex and A and dp > 0)
        misc["negative full loss"] += int(F < 0)
        misc["negative single loss"] += int(lf < 0)
    if eligible:
        H = (s - S) * S + (r - s) * v + P
        B = w * S + s * (S - v) + P
        for idx, (name, (c, x, y, z, u), pos, len0) in enumerate(mixes):
            # Exact averages with denominator S^2, including averaged vertex positive part.
            check("42+", r * v * S - pos * S - R * y, S3)
            if not idx:
                check("42H", (H - a * S) * S + f * c - (s - S) * x, S3)
            check("42B", (B - a * S) * S + f * c - (s - 2 * S) * x + S * y, S3)
        for j, V in [(1, H), (2, B)]:
            check("untyped", 3 * V - 2 * a * S - 3 * d * (s - j * S), 3 * SS)
            check("n-plan", 2 * V - nonpriority(s, f, j), 2 * SS)
        for i, q2, rhs0, rhs1 in maxima43(s, f, k == 3):
            lhs = 2 * ((2 * S - q2) * H + q2 * B)
            check("43a" + str(i), lhs - S * rhs0, 4 * S3)
            check("43b" + str(i), lhs - S * rhs1, 4 * S3)
    # X,Z use 6 S^3 units
    X = 6 * S * (w * S - s * v) + 2 * S * r * (v - t) + 6 * r * t * (S - f)
    Z = 6 * S * ((w + C) * S - s * v) - 6 * r * f * t
    for m, j, e, pair, multi in maxima44(s, pr):
        check("44X", X - S * (6 * E0 + pair), 6 * S3)
        check("44Z", Z - S * (6 * E0 + multi), 6 * S3)
        misc["44X negative"] += int(6 * E0 + pair < 0)
        misc["44Z negative"] += int(6 * E0 + multi < 0)
    special = min((S - Q) * SS, (S - o) * max(0, s * S - R * f)) if pr else 0
    check("45X", X - 6 * (E0 * S + G - (S - Q) * SS), 6 * S3)
    check("45Z", Z - 6 * (E0 * S + G + K * SS - special), 6 * S3)
    three = 9 * ((w + C) * S - s * v - E0) + 3 * r * v
    for m in range(4):
        due = 3 * m * K * S + max(
            -9 * d * S * max(0, 2 - m),
            a * S * (m + 6) + (6 * K * S if m < 3 else 0) - 9 * (b - o) * s,
        )
        check("3known", three - due, 9 * SS)
        if m < 3:
            check("3unknown", (three - 3 * m * K * S + 9 * (S - Q) * S) * S - 9 * G, 9 * S3)
    for q, n, mul in [(4, 3, 0), (4, 4, 1), (5, 5, 0)]:
        raw = 3 * ((w + (q - 2) * C) * S - s * v - E0)
        check(
            "46known",
            raw + mul * r * v - 3 * n * K * S - 3 * max(0, a * S - (b - o) * s),
            3 * SS,
        )
        check("46unknown", (raw - 3 * (n - 1) * K * S) * S - 3 * G, 3 * S3)


def main():
    global loc
    depth = [0] * 6
    heights = Counter()
    entries = Counter()
    clips = 0
    for line, box, lev, route, act, vlist, mlist in read():
        k, l, h, fa, fb = box
        heights[k] += 1
        depth[k] = max(depth[k], lev)
        g, D, N, actions = parse(box, act, vlist, mlist)
        entries["notifications"] += act
        for mode, (v, t, pairs, mixes) in actions.items():
            entries["state vectors"] += 1
            entries["v>1"] += int(v > S)
            entries["guarded mixtures"] += sum(
                int(length > 1) for label, avg, pos, length in mixes
            )
            entries["positive part strict"] += sum(
                pos > max(avg[0], 0) for label, avg, pos, length in mixes
            )
            for label, avg, pos, length in mixes:
                bands[label] += 1
            for s, f in sorted(set(product((l, h), (fa, fb)))):
                loc = (line, k, mode, s, f)
                point(k, s, f, mode, act, g, D, N, v, t, pairs, mixes)
            # Only (45) second row has a non-concave hinge. It is nonincreasing in f.
            if k in (1, 4) and l * S < R * fb < h * S:
                # s = R*f exactly, with denominator S^2.
                loc = (line, k, mode, "s=Rf", fb)
                E0 = lam * (D if mode == "L" else N if mode == "N" else 0)
                G = ((g + D) * SS + (mu * bv * fb if act else 0)) if mode == "A" else 0
                gap = (w + C - K) * SS - R * fb * v - r * fb * t - E0 * S - G
                check("45Z-kink", gap, S3)
                clips += 1
    assert heights == {1: 4108, 0: 697, 2: 2, 3: 1, 4: 1, 5: 2}
    print("PASS, categories in file order:", dict(heights), "depth by category:", depth)
    print(
        "menu sizes:", {k: len(v) for k, v in menus.items()}, "plan assignments:", dict(bands)
    )
    print("counts", dict(entries))
    print("checks", sum(count.values()), "zeros", sum(zeros.values()), "extra(45)", clips)
    print("diagnostics:", dict(misc))
    for name in sorted(count):
        gap, den, where = lowest[name]
        print(name, count[name], zeros[name], Fr(gap, den), where)


if __name__ == "__main__":
    main()
