"""Expand the other-position test into an intercept and two slopes.
All arithmetic exact. Uses only the parser and menu constants from direct.py.
"""

import sys
from collections import Counter
from fractions import Fraction as Fr
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

if not __debug__:
    raise RuntimeError("assertions required")
spec = spec_from_file_location("direct_prices", Path(__file__).with_name("direct.py"))
D = module_from_spec(spec)
spec.loader.exec_module(D)
S, SS, r, C, a, lam = D.S, D.SS, D.r, D.C, D.a, D.lam
menus = D.pc


def main():
    # For q_i use 2*q_i=L+R*f; index 3 has Z=(1-f)/2.
    qtypes = [(0, 0, -1), (0, 2, 1), (1, 1, 1), (2, 0, 1)]
    minima = [[10**100 for _ in range(4)] for _ in range(2)]
    nums = Counter()
    fn = Counter()
    sn = Counter()
    for line, box, lev, path, act, vals, bag in D.read():
        k, l, h, fa, fb = box
        g, tax, miss, actions = D.parse(box, act, vals, bag)
        for mode, (v, t, _, _) in actions.items():
            if mode not in "AHL":
                continue
            P = lam * ((g + tax) if mode == "H" else g if mode == "L" else 0)
            H0 = r * v - SS + P
            for vert, (c, x, y, z, U) in enumerate(menus):
                Delta = C * S - r * v + x * S
                for nond in (0, 1):
                    ds = S - v - x - y + (1 - nond) * z
                    sn[(ds > 0) - (ds < 0)] += 4
                    priced = (l if ds >= 0 else h) * 4 * ds
                    intercept = (
                        4 * H0 - a * S - 2 * c * S + 4 * x * S - 4 * nond * U * S * (k == 3)
                    )
                    for j, (L, R, sign) in enumerate(qtypes):
                        df = (
                            2 * R * Delta
                            - a * S
                            - 2 * (j == 3) * (y - z) * S
                            - 4 * nond * U * S * sign * (k != 3)
                        )
                        fn[(df > 0) - (df < 0)] += 1
                        gap = (
                            intercept
                            + 2 * L * Delta
                            + 2 * (1 + (j == 3)) * (y - z) * S
                            + priced
                        ) * S + df * (fa if df >= 0 else fb)
                        assert gap >= 0, (line, mode, vert, nond, j, Fr(gap, 4 * SS * S))
                        nums[nond, j] += 1
                        if gap < minima[nond][j]:
                            minima[nond][j] = gap
    # Independent corner calculator must give the identical minimum for each q and role.
    with Path(sys.argv[1]).open(encoding="utf-8") as stream:
        expected = {
            row.split()[0]: Fr(row.split()[3]) for row in stream if row.startswith("43")
        }
    for d in (0, 1):
        for j in range(4):
            name = "43" + "ab"[d] + str(j)
            gap = Fr(minima[d][j], 4 * SS * S)
            assert expected[name] == gap, name
            print(name, nums[d, j], "exact minimum", gap)
    print("signed price slopes (-,0,+)", sn[-1], sn[0], sn[1])
    print("signed f slopes (-,0,+)", fn[-1], fn[0], fn[1])
    print("PASS", sum(nums.values()), "unmerged affine checks, per-q minima match")


main()
