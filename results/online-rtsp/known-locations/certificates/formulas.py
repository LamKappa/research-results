"""Exact affine forms and free-variable charges for the decision certificate.

The order of lines agrees with the order in the Lean declarations. All input
rates and row coefficients are rational. In the final column matrix we round
down at scale K. The proof deals explicitly with this loss of accuracy.
"""

from array import array
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations

# Parameters of the ordinary piecewise quadratic. Only knots at or below
# 0.28 can contribute to the sampled slopes.
S = Q(3, 2)
z = Q(0)
one = Q(1)
B0 = Q(7, 25)
AA = Q(189999, 1000000)
P = 10**6
K = 10**14
L = 10**12
D = 16
data = tuple(
    Q(v, 10**7)
    for v in (15869579, 80083, 2263, 1127745, 1048927, 2543864, 1530984, -6892464)
)


def g(p):
    a, b, c, *w = data
    return (
        c
        + p * (b + a * p)
        + sum(
            d * max(z, p - l) ** 2
            for d, l in zip(w, map(Q, (".14", ".21", ".27", ".325", ".4")))
        )
    )


def tables():
    n = 48
    T = [j * B0 / n for j in range(n + 1)]
    ordinary = [(g(z), z, z)]
    for s, t in zip(T, T[1:]):
        b = (g(t) - g(s)) / (t - s)
        ordinary.append((g(s) - s * b, b, s))
    ordinary.append((g(B0) - B0, one, B0))
    O = tuple((u, b, z) for u, b, _ in ordinary)
    old = tuple(
        h
        for u, b, p in ordinary
        for h in [
            (u - Q(".2") * p * p, b, z),
            (u + Q(".044") * p * p, b, Q(".56") * p * p),
        ]
    )
    e = Q(".00050")
    q = Q("1.407")
    a = Q("1.730")
    r = Q(".68")
    m = Q("1.435")
    assert one / (16 * q * n * n) < e - Q(".00048") and 2 * a * B0 < 1
    new = []
    for j in range(n + 1):
        b = Q(j, n)
        t = b * b / (4 * m * m)
        new.extend([(e + (a - 2 * m) * t, b, r * t), (e - b * b / (4 * q), b, z)])
    new.extend(
        [(e + B0 * B0 * a - B0, one, r * B0 * B0), (e + B0 * B0 * q - B0, one, z)]
    )
    assert all(u <= g(z) for u, _, _ in O)
    assert all(
        0 <= b <= 1 and u + b >= t >= 0 and 1 + u - t > Q(".75")
        for u, b, t in (*O, *old, *new)
    )
    return O, old, tuple(new)


O, OLD, H = tables()


def tangent(slope0, intercept, ceiling, tau):
    out = []
    for j in range(49):
        t = B0 * j / 48
        a, b, _, *parts = data
        slope = (
            2 * a * t
            + b
            + sum(
                2 * u * max(z, t - p)
                for u, p in zip(parts, map(Q, (".14", ".21", ".27", ".325", ".4")))
            )
        )
        k = slope - 2 * tau * t
        e = g(t) - slope * t + 2 * tau * t * t + Q(".00002")
        if not j:
            e += Q(".00005")
            k = z
        out.append((e, k, t * t))
    out.append((g(B0) - B0, one, B0**2))
    E = [
        item
        for e, k, t2 in out
        for item in ((e - ceiling * t2, k, z), (e + intercept * t2, k, slope0 * t2))
    ]
    assert len(E) == 100 and all(
        0 <= b <= 1 and u + b >= t >= 0 and 1 + u - t > Q(".75") for u, b, t in E
    )
    assert data[1] * B0 / 48 <= Q(".00005")
    assert (sum(data[3:6]) + data[0] + ceiling) * (B0 / 48) ** 2 / 4 < Q(".00002")
    return tuple(E)


TANGENT = tangent(Q(".56"), Q(".044"), Q(".20"), Q(".12"))
WIDE = tangent(Q(".67"), Q(".076"), Q(".25"), Q(".17"))


def signed(v):
    a = array("q", (x * K // 1 for x in v))
    assert len(a) == D and all(abs(u) <= 200 * K for u in a)
    return a


def mat(raw):
    m = array("q")
    for row in raw:
        m.extend(signed(row))
    return m


def card(action):
    if type(action) is str:
        return action
    assert type(action) is list
    return tuple(tuple(row) if type(row) is list else row for row in action)


def cap(q):
    return min(q * 2, q + Q(1, 2))


def rate(i):
    assert type(i) is int and 0 <= i <= P and i % 25000 == 0
    return Q(i, P)


def charge(a, observed):
    """The twelve unconstrained price coefficients in a specified observation order."""
    b = [z] * 12
    if type(a) is str:
        if a == "oldtotal":
            b[:4] = [-one] * 4
        elif a == "reserve":
            b[8:] = [-one] * 4
        elif a != "plain":
            i = int(a[-1])
            name = a[:-1]
            if name == "capLive":
                b[i] = one
                b[4 + i] = -one
            elif name == "cap":
                b[i] = -one
            elif name == "miss":
                b[i] = one
            elif name == "child":
                b[i] = S
            else:
                raise ValueError(a)
        return b
    tag, *v = a
    if tag.startswith("y"):
        assert tag[1:] in ("head", "fhead", "prior", "tangent", "later", "flater")
        tag = tag[1:]
    if tag in ["old", "forest", "kept"]:
        for j, t in enumerate(v[-4:]):
            q = rate(t)
            if tag == "forest" and 0 < q < 1:
                b[j] = q
                b[8 + j] = 1 - q
            else:
                b[j] = cap(q)
    elif tag in ["mix", "twig", "tmix", "ttwig"]:
        n, i, u, t = v
        q = rate(t)
        if tag in ("mix", "tmix"):
            b[i] = q
            b[i + 8] = 1 - q
        else:
            b[i] = cap(q)
        for j in range(n, 4):
            b[j] = S * Q(u, P)
    else:
        i = v[0]
        q = rate(v[-1])
        if tag in ["head", "prior", "tangent", "last", "local", "clast", "clocal"]:
            b[i + 4] = one
            if tag in ["last", "local", "clast", "clocal"]:
                for j in (i,) if tag in ["local", "clocal"] else observed:
                    b[j + 4] -= Q(v[1], P)
        elif tag in ["fhead", "flater"]:
            b[i] = q
            b[i + 8] = 1 - q
        else:
            assert tag in ["measured", "later"]
            b[i + 4] = cap(q) if tag == "measured" else one
    return b


def form(*terms):
    h = [z] * D
    for j, r in terms:
        h[j] += r
    return h


def ordinary(paid, extra=()):
    for u, b, t in O:
        A = 1 + u
        yield form(
            (2, one),
            (3, (b - 1) / A),
            (4, -one / A),
            (5, -one / A),
            *((j, -v * (u + b) / A) for j, v in paid),
            *extra,
        )


@lru_cache(None)
def functions(a, curve):
    """Matrices whose support maxima enter the vertex and ray prices."""
    Hnow = WIDE if curve else H
    if type(a) is str:
        if a == "plain":
            return [
                mat(form((2, 1 + u), (3, b - 1), (4, -1), (5, -1)) for u, b, _ in O)
            ]
        if a == "oldtotal":
            return [mat([form((3, 1), (5, 1), (1, Q(1, 2)), (6, -Q(1, 2)))])]
        if a == "reserve":
            return [mat([form((11, 1))])]
        i = int(a[-1])
        if a[:-1] == "child":
            return [mat(ordinary([(15, S)])), mat(ordinary([(7 + i, 1), (15, -S)]))]
        if a[:-1] == "capLive":
            return [mat([form()])]
        return [mat([form((7 + i, Q(2, 3) if a[:-1] == "cap" else -Q(2, 3)))])]
    tag, *args = a
    geometric = tag.startswith("y")
    if geometric:
        assert tag[1:] in ("head", "fhead", "prior", "tangent", "later", "flater")
        tag = tag[1:]
    if tag in ["old", "forest", "measured"]:
        if tag == "measured":
            i, q = args
            return [mat(ordinary([(7 + i, rate(q))]))]
        paid = []
        tax = []
        for j, n in enumerate(args):
            q = rate(n)
            if q:
                paid.append((j + 7, q))
            if tag == "forest" and 0 < q < 1:
                tax.extend(((j + 12, S - q), (j + 7, q - 1)))
        return [mat(ordinary(paid, tax))]
    if tag == "kept":
        J, *t = args
        work = [(j + 7, rate(n)) for j, n in enumerate(t) if n]
        return [
            mat(
                form(
                    (2, 1),
                    (3, b - 1),
                    (4, -1),
                    (5, -1),
                    (7 + j, -ta),
                    *((7 + i, u) for i in J),
                    *((i, -b * q) for i, q in work),
                )
                for u, b, ta in Hnow
                for j in J
            )
        ]
    if tag in ("mix", "twig", "tmix", "ttwig"):
        k, i, h, n = args
        ga = Q(h, P)
        q = rate(n)
        records = []
        for u, b, t in TANGENT if tag in ("tmix", "ttwig") else Hnow:
            for j in range(k):
                d = 1 + u - (t if i == j else z)
                e = (max(z, 1 - ga * d) - b) / d
                r = form(
                    (2, one / d),
                    (3, (b - 1) / d),
                    (4, -one / d),
                    (5, -one / d),
                    (7 + i, -(u + b) * q / d),
                    (7 + j, -t * (1 - q if i == j else one) / d),
                    *((7 + s, u / d if s < k else e) for s in range(4)),
                )
                if tag in ("mix", "tmix"):
                    r[12 + i] += S - q
                    r[7 + i] += q - 1
                records.append(r)
        return [mat(records)]
    i = args[0]
    q = rate(args[-1])
    forest = tag in ("fhead", "flater")
    later = tag in ("later", "flater")
    stamp = Q(args[1], P) if tag in ("last", "local", "clast", "clocal") else z
    records = []
    for u, b, t in (
        OLD
        if tag == "prior"
        else TANGENT
        if tag in ("tangent", "clast", "clocal")
        else Hnow
    ):
        den = (1 + u - (z if later else t)) * (one if forest else cap(q))
        risk = max(z, stamp - (one - b) / den) / 2
        r = form(
            (2, (1 + u) / den),
            (3, (b - 1) / den + stamp),
            (5, (b - 1) / den + stamp),
            (4, -one / den),
            (7 + i, -(u + b) * q / den),
            (1, risk),
            (6, -risk),
        )
        if geometric:
            # Put D+y' in place of sigma, where d=(V-(1+alpha)-alpha*x-r)/alpha.
            e = r[5]
            r[5] = z
            r[0] -= e * (1 + AA) / AA
            r[4] += e / AA
            r[1] -= e
            r[11] -= e * (1 + 1 / AA)
            r[6] += e
        if later:
            r[7 + args[1]] -= t / den
        else:
            r[7 + i] -= (one - q) * t / den
        if forest:
            r[12 + i] += S - q
            r[7 + i] += q - 1
        records.append(r)
    return [mat(records)]


# Root simplices for the four possible heavy-prefix lengths.
def solve(rows, values):
    n = len(rows)
    m = [[Q(z) for z in row] + [Q(b)] for row, b in zip(rows, values, strict=True)]
    for i in range(n):
        j = next((j for j in range(i, n) if m[j][i]), -1)
        if j < 0:
            return
        m[j], m[i] = m[i], m[j]
        t = m[i][i]
        m[i] = [v / t for v in m[i]]
        for j in range(n):
            if i == j:
                continue
            z = m[j][i]
            m[j] = [v - z * c for v, c in zip(m[j], m[i])]
    return tuple(row[-1] for row in m)


def origin(active):
    # inequalities a.m >= b
    T = [((1, -1, 0, 0), 0), ((0, 1, -1, 0), 0), ((0, 0, 1, -1), 0), ((0, 0, 0, 1), 0)]
    if active > 0:
        T.append((tuple(int(j + 1 == active) - 2 * int(j == 3) for j in range(4)), 0))
    if active < 3:
        T.append((tuple(2 * int(j == 3) - int(j == active) for j in range(4)), 0))
    return tuple(T)


def value(x, h):
    row, b = h
    return sum((y * z for y, z in zip(x, row)), Q(0)) - b


@lru_cache(None)
def vertices(poly):
    candidates = set()
    for triple in combinations(poly, 3):
        x = solve([(1, 1, 1, 1)] + [r for r, b in triple], [1] + [b for r, b in triple])
        if x and min(value(x, h) for h in poly) >= 0:
            candidates.add(x)
    return tuple(sorted(candidates))


def covers(active):
    return vertices(origin(active))
