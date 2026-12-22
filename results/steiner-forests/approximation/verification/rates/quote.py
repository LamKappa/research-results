"""Read-only decoder of the price and f rectangles. No recursive SF implementation.
The price argument is the internal price before the public cap.
The source cut uses tariff(). A subsequent notification only changes the returned v.
"""

from collections import namedtuple
from fractions import Fraction as F
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

root = Path(__file__).resolve().parent
spec = spec_from_file_location("rate_boxes", root / "engine.py")
E = module_from_spec(spec)
spec.loader.exec_module(E)
Tariff = namedtuple("Tariff", "g D missing may_notify")


class Atlas:
    def __init__(self, path=root):
        path = Path(path)
        self.cfg = c = E.Config(path / "config.json")
        self.r = F(c.r, E.T)
        self.R = F(c.R, E.T)
        self.minimum = F(c.floorv, E.T)
        self.ceiling = (2 + 2 * 10**12) * self.r
        self.trees = {}
        entries = E.stream(path / "tree.tsv")
        self.leaves = [0] * 6
        self.depth = [0] * 6

        def decoder(box, depth):
            row = next(entries)
            if row in ("s", "f"):
                b, c1 = E.cut(box, row)
                i = 2 if row == "s" else 4
                return (i, b[i], decoder(b, depth + 1), decoder(c1, depth + 1))
            act, nums, plans = E.leaf(row)
            E.check(c, box, act, nums, plans)
            # Algorithms store only the public values. Other values are proof data.
            if not E.triggers(self.cfg, box, act) and act:
                raise ValueError("access")
            arena = list(E.knobs(self.cfg, box, act))
            if len(arena) != len(nums):
                raise ValueError("leaf")
            vals = {k: v for (k, e), v in zip(arena, nums)}
            self.leaves[box[0]] += 1
            self.depth[box[0]] = max(self.depth[box[0]], depth)
            return {k: v for k, v in vals.items() if k[1] in ((), "v")} | {"permit": act}

        for raw in E.tables(c):
            self.trees[raw[0]] = decoder(raw, 0)
        if next(entries, E.END) is not E.END:
            raise ValueError("trailing entries")

    def index(self, price, f, priority, notified):
        if (
            type(price) not in (F, int)
            or type(f) not in (F, int)
            or type(priority) is not bool
            or type(notified) is not bool
        ):
            raise ValueError("price and f must be exact, flags must be bool")
        if (
            not 0 <= price <= self.ceiling
            or not 0 <= f <= 1
            or (not priority and f != 1)
            or priority
            and notified
        ):
            raise ValueError("invalid argument to lookup")
        if priority:
            return 4 if price >= self.r else 1
        if price < self.r:
            return 0
        if price >= self.R:
            return 3
        return 2 if notified else 5

    def enter(self, price, f, priority, notified):
        k = self.index(price, f, priority, notified)
        s = min(self.r if priority else self.R, price)
        item = self.trees[k]
        while type(item) == tuple:
            i, b, lo, hi = item
            item = lo if (s if i == 2 else f) * E.T <= b else hi
        return item

    def tariff(self, price, f, priority):
        m = self.enter(price, f, priority, False)
        return Tariff(*[F(m[i, ()], E.T) for i in ("g", "D", "N")], bool(m["permit"]))

    def response(self, price, f, priority, case, notified=False):
        if (
            type(notified) is not bool
            or type(case) is not str
            or case not in tuple(E.cases)
            or (notified and (case in "LN" or priority))
        ):
            raise ValueError("incompatible state and notification")
        m = self.enter(price, f, priority, notified and case != "X")
        return F(m[case, "v"], E.T)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    a = Atlas()
    print("leaves", a.leaves, "depth", a.depth)
    e = F(1, 10**25)
    for s in (0, a.r - e, a.r, a.r + e, a.R - e, a.R, a.ceiling):
        for pr in (True, False):
            for f in (0, F(17, 19), 1) if pr else (1,):
                g = a.tariff(s, f, pr)
                if s >= a.r:
                    assert g == Tariff(0, F(a.cfg.Q, E.T), F(a.cfg.Q, E.T), False)
                for case in E.cases:
                    v = a.response(s, f, pr, case)
                    if s >= a.r:
                        assert v == 0
                    if not pr and case in "AHX":
                        t = a.response(s, f, pr, case, True)
                        if s >= a.R:
                            assert t == 0
                        elif s >= a.r:
                            assert t == (0 if case == "X" else a.minimum)
                        elif case in "AH":
                            assert v == t and t >= a.minimum
    print("PASS public prices, active v and the two cutoffs")
