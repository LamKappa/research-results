"""Match all six public tree traversals to the separately decoded certificate."""

from collections import Counter
from fractions import Fraction as Fr
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path

if not __debug__:
    raise RuntimeError("assertions required")
here = Path(__file__).resolve().parent


def module(name, path):
    s = spec_from_file_location(name, path)
    obj = module_from_spec(s)
    s.loader.exec_module(obj)
    return obj


D = module("price_independent", here / "direct.py")
Q = module("price_actual", here.parent / "quote.py")
atlas = Q.Atlas()
S = D.S
r, R = Fr(D.r, S), Fr(D.R, S)
ceiling = (2 + 2 * 10**12) * r
assert (
    atlas.r == r and atlas.R == R and atlas.minimum == Fr(D.bv, S) and atlas.ceiling == ceiling
)
assert list(atlas.trees) == [1, 0, 2, 3, 4, 5]
assert Path(Q.E.__file__).resolve() == here.parent / "engine.py"
# Reconstruct expected nodes, domains, leaf addresses and public replies with no submitted decoder.
expected = {}
centres = []
corners = set()
probes = Counter()
profiles = set()
meter = Counter()
lines = []
for number, record in enumerate((here.parent / "tree.tsv").read_text("ascii").splitlines(), 1):
    key, value = record.split("\t")
    assert key == str(number)
    lines.append(value)
byline = {}
for line, box, lev, route, flag, vals, plan in D.read():
    k, l, h, a, b = box
    g, fee, missing, actions = D.parse(box, flag, vals, plan)
    leaf = {(key, ()): amt for key, amt in zip(("g", "D", "N"), (g, fee, missing))}
    leaf.update({(mode, "v"): state[0] for mode, state in actions.items()})
    leaf["permit"] = flag
    byline[line] = (box, route, leaf)
    centres.append((k, Fr(l + h, 2 * S), Fr(a + b, 2 * S)))
    for x, v in product([l, h], [a, b]):
        corners.add((k, Fr(x, S), Fr(v, S)))
        if k in (1, 4):
            profiles.add(Fr(v, S))
index = 0


def compare(box, here_node, path):
    global index
    kind, l, h, a, b = box
    row = lines[index]
    index += 1
    if row not in ("s", "f"):
        exp, expected_route, values = byline[index]
        assert exp == box and expected_route == path and here_node == values, (index, kind)
        expected[kind, path] = values
        meter["leaf"] += 1
        return
    assert type(here_node) is tuple and len(here_node) == 4
    i, bound, left, right = here_node
    assert i == (2 if row == "s" else 4) and bound == (box[i] + box[i - 1]) // 2
    x = list(box)
    x[i] = bound
    y = list(box)
    y[i - 1] = bound
    expected[kind, path] = (i, bound)
    meter["internal"] += 1
    compare(tuple(x), left, path + "L")
    compare(tuple(y), right, path + "R")


for box in D.roots:
    compare(box, atlas.trees[box[0]], "")
assert index == len(lines)


def find(k, price, f):
    external = min(price, r if k in (1, 4) else R)
    path = ""
    while type(expected[k, path]) is tuple:
        i, mid = expected[k, path]
        v = external if i == 2 else f
        cmp = v.numerator * S - mid * v.denominator
        if cmp == 0:
            meter["exact split ties"] += 1
        path += "L" if cmp <= 0 else "R"
    return expected[k, path]


def check(price, f, pr):
    if pr:
        k = 1 if price < r else 4
    else:
        k = 0 if price < r else 5 if price < R else 3
    res = find(k, price, f)
    expected_tariff = (
        Fr(res["g", ()], S),
        Fr(res["D", ()], S),
        Fr(res["N", ()], S),
        bool(res["permit"]),
    )
    assert atlas.tariff(price, f, pr) == expected_tariff
    meter["tariff"] += 1
    for case in "AHLXN":
        for hit in [False, True] if not pr and case in "AHX" else [False]:
            cat = 2 if (hit and r <= price < R and case in "AH") else k
            item = find(cat, price, f) if cat != k else res
            wanted = Fr(item[case, "v"], S)
            assert (
                item["g", ()] == res["g", ()]
                and item["D", ()] == res["D", ()]
                and item["N", ()] == res["N", ()]
            )
            observed = atlas.response(price, f, pr, case, hit)
            assert observed == wanted, (price, f, pr, case, hit, observed, wanted)
            if hit and case in "AH" and price < R:
                assert observed >= atlas.minimum
            if price >= (r if pr else R):
                assert observed == 0
            assert price * observed == min(price, r if pr else R) * observed
            probes[cat] += 1


for k, price, f in centres:
    check(price, f, k in (1, 4))
for k, price, f in sorted(corners):
    check(price, f, k in (1, 4))
eps = Fr(1, 10**45)
profiles.update([Fr(0), Fr(1, 3), Fr(1, 2), Fr(99, 101), Fr(1)])
for price in (Fr(0), r - eps, r, r + eps, R - eps, R, R + eps, ceiling - eps, ceiling):
    check(price, Fr(1), False)
    for f in sorted(profiles):
        check(price, f, True)
bad = [
    (-eps, 1, False, "L", False),
    (ceiling + eps, 1, False, "H", False),
    (r, 0, False, "A", False),
    (r, 1 + eps, True, "H", False),
    (r, -eps, True, "A", False),
    (r, 1, True, "A", True),
    (R, 1, False, "N", True),
    (R, 1, False, "L", True),
    (R, 1, False, "?", False),
    (0.0, 1, False, "A", False),
    (R, 1.0, False, "X", False),
]
for args in bad:
    try:
        atlas.response(*args)
    except ValueError:
        pass
    else:
        raise AssertionError(args)
print(
    "root order", list(atlas.trees), "leaf counts by class", atlas.leaves, "depths", atlas.depth
)
print(
    "centres",
    len(centres),
    "corners (incl. category)",
    len(corners),
    "priority f profiles",
    len(profiles),
)
print("tree and query counts", dict(meter))
print(
    "responses by active category",
    dict(sorted(probes.items())),
    "total",
    sum(probes.values()),
    "invalid rejected",
    len(bad),
)
print("PASS tree identity, public tariffs, notification overrides and cutoffs")
