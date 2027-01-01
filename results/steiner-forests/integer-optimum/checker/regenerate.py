#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Rebuild the price certificate from the printed tables, without saved actions.

Adapted from the Steiner Forest 1.6563 price-search code. This edition reads
a PDF, uses its prescribed subdivision and solves one linear program per leaf.
The independent arithmetic verifier is numbers/replay.py.
"""
import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import unicodedata

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import prices

T = prices.T  # D_s, the common grid denominator
# Decision inequality and the three stopping intervals, in clock-file order.
CLOCK = (35895308, 47137963, 62152656, 8348674, Fraction(".940454003"))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def ticks(decimal):
    scaled = T * Fraction(decimal)
    require(scaled.denominator == 1, f"Not on the printed grid: {decimal}")
    return scaled.numerator


def parameters(menus):
    """Constants transcribed from the paper. Keys match the replay format."""
    # The decision inequality, group awards, purchase prices and local tests.
    p = {k: ticks(v) for k, v in dict(
        r="1.6563", R="2.052", a=".652336", w=".264747", vmax="1.30",
        doc=".080", rate=".136", due=".19", ex=".109", phi=".50",
        active=".075", portion=".465", floorv=".1143",
    ).items()}
    # The two grids and "Parameters and exact restrictions".
    p.update(grid=[ticks(x) for x in ("0", ".22", ".39", ".475", "1")],
             Q=121957969076122, root=1, sat=3, K=54368756243957,
             b3=105923963794836, d=82970759411496, o=110260087287818,
             t=63853036473301, fees={"sr": ticks(".54")}, menus=menus)
    p["offer"] = [0, 29035819055692, 93138480538813, p["Q"], p["Q"]]
    # Appendix G uses the tighter monetary tolerance. The remaining fields
    # are aliases or fixed zero entries required by the original file format.
    p.update(tol=805306, d1=p["d"], ext=p["o"], unit=p["doc"],
             fee=2*p["doc"], B1=0, B2=0, y1=0)
    return p


def printed_data(pdf):
    raw = subprocess.check_output(["pdftotext", "-layout", "-enc", "UTF-8",
                                   str(pdf.resolve(strict=True)), "-"])
    text = unicodedata.normalize("NFKC", raw.decode("utf-8"))
    text = text.translate(str.maketrans("−–—", "---"))
    pos = re.search(r"(?m)^\s*Menu\s+Vertex IDs\s*$", text)
    require(pos, "Cannot find the Appendix G menu. Use the typeset PDF.")
    require(str(T) in text[max(0, pos.start()-600):pos.start()],
            "Missing or unexpected D_s in Appendix G")
    menus, panels = text[pos.end():].split("Vertices 01-43", 1)
    first, rest = panels.split("Vertices 44-69", 1)
    last, trees = rest.split("The thirteen subdivision trees", 1)
    # The 14 entries are c, x, y, z, L, D, J, lambda, u', ell, rho, d1, d2, rho+.
    vertices = {i: [0]*14 for i in range(1, 70)}
    rows = re.compile(r"(?m)^[ \t]*(\d\d)((?:[ \t]+-?\d+){6})[ \t]*$")

    def fill(panel, expected, columns):
        require([int(i) for i, _ in panel] == list(expected),
                "Incomplete or out-of-order plan panel")
        for idx, values in panel:
            for col, value in zip(columns, values.split(), strict=True):
                vertices[int(idx)][col] = int(value)

    fill(rows.findall(first), range(1, 44), (0, 1, 2, 5, 8, 11))
    joined = rows.findall(last)
    fill(joined[:26], range(44, 70), (0, 1, 2, 3, 4, 5))
    fill(joined[26:], range(44, 70), (6, 9, 10, 11, 12, 13))
    special = re.findall(r"(\d+)\s*/\s*D\s*s\s+at ID 44", last)
    require(len(special) == 1, "Cannot recover lambda for ID 44")
    vertices[44][7] = int(special[0])

    blocks = re.split(r"\b(Ordinary|Priority|Upgraded)\b", menus)
    require(blocks[1::2] == ["Ordinary", "Priority", "Upgraded"] and not blocks[0].strip(),
            "Unexpected menu labels")
    ids = [list(map(int, block.split())) for block in blocks[2::2]]
    require([len(v) for v in ids] == [25, 26, 57]
            and all(len(set(v)) == len(v) for v in ids)
            and set().union(*ids) == set(vertices), "Invalid menu IDs")
    menu_data = {name: [vertices[i] for i in order]
                 for name, order in zip("noc", ids)}

    require(re.search(r"Roots 6-13 each consist of a single o\b", trees),
            "Missing single-leaf convention for roots 6 through 13")
    title = re.search(r"Root\s+Preorder, read wrapped strings continuously", trees)
    require(title, "Missing subdivision table")
    table = trees[title.end():].lstrip().split("\n\n", 1)[0]
    words = []
    for line in table.splitlines():
        fields = line.split()
        if not fields:
            continue
        if len(fields) == 2 and fields[0] == f"{len(words)+1:02d}":
            words.append("")
        else:
            require(len(fields) == 1 and words, "Unexpected subdivision row")
        require(re.fullmatch("[126ox]+", fields[-1]), "Invalid subdivision characters")
        words[-1] += fields[-1]
    require(len(words) == 5, "Expected five printed tree strings")
    return parameters(menu_data), words + ["o"]*8


def roots(p):
    """Ordinary low, priority low, ordinary high, ordinary capped,
    priority high, priority capped. The halves are ordered bottom first."""
    r, R = p["r"], p["R"]
    for kind, (left, right) in enumerate(((0, r), (0, r), (r, R),
                                          (R, R), (r, R), (R, R))):
        columns = sorted({left, right})
        intervals = ((0, T//2), (T//2, T)) if kind in (1, 4, 5) else ((T,),)
        for levels in intervals:
            corners = [(s, f) for f in levels for s in columns]
            if len(corners) == 4:
                a, b, d, c = corners
                yield kind, (a, b, c)
                yield kind, (a, d, c)
            else:
                yield kind, tuple(corners)


def preorder(p, words):
    """Emit split numbers or (domain, corners, use_zero_lower_bound)."""
    records = []
    for (kind, corners), word in zip(roots(p), words, strict=True):
        pending = [corners]
        for char in word:
            require(pending, "Trailing characters in a subdivision")
            cell = pending.pop()
            if char in "ox":
                records.append((kind, cell, int(char == "o")))
                continue
            edge = int(char)
            i, j = divmod(edge, 4)
            require(0 <= i < j < len(cell), "Invalid bisection")
            twice = [a+b for a, b in zip(cell[i], cell[j])]
            require(all(x % 2 == 0 for x in twice), "Midpoint off grid")
            mid = tuple(x//2 for x in twice)
            records.append(edge)
            for k in (j, i):
                pending.append(cell[:k]+(mid,)+cell[k+1:])
        require(not pending, "Truncated subdivision")
    leaves = [row for row in records if isinstance(row, tuple)]
    require(len(records) == 473 and len(leaves) == 243
            and Counter(k for k, _, _ in leaves) == dict(enumerate((30, 205, 1, 1, 4, 2)))
            and sum(len(c) for _, c, _ in leaves) == 694,
            "Unexpected shape of the subdivision forest")
    return records


class Linear(dict):
    """Integer sparse affine form. Index -1 is the constant term."""
    def __init__(self, value=0):
        super().__init__(value if isinstance(value, dict) else {-1: value})

    def __add__(self, other):
        total = Linear(self)
        for key, a in Linear(other).items():
            total[key] = total.get(key, 0) + a
        return total

    __radd__ = __add__

    def __mul__(self, b):
        return Linear({i: b*x for i, x in self.items() if x})

    __rmul__ = __mul__

    def __neg__(self):
        return self*(-1)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other


class System:
    """One price leaf. Variables in the floating-point solve use real units."""
    def __init__(self):
        self.bounds = []
        self.rows = []

    def variable(self, lo, hi):
        index = len(self.bounds)
        self.bounds.append((lo, hi))
        return Linear({index: T})

    def add(self, label, margin, scale):
        self.rows.append((label, margin, scale))

    def solve(self):
        from scipy.optimize import linprog
        from scipy.sparse import csr_matrix
        # Scale each margin for the simplex solver. Use a smaller shortfall
        # than 805306/T, reserving room for solver error and quantization.
        values, columns, starts, rhs = [], [], [0], []
        for name, expr, scale in self.rows:
            for i, a in expr.items():
                if i >= 0 and a:
                    values.append(-a/scale)
                    columns.append(i)
            starts.append(len(columns))
            allowance = 0 if name in ("simplex", "reserve", "receipt", "notification") else 8e-10
            rhs.append(expr.get(-1, 0)/scale + allowance)
        n = len(self.bounds)
        matrix = csr_matrix((values, columns, starts), shape=(len(rhs), n))
        result = linprog([0.0]*n, A_ub=matrix, b_ub=rhs, method="highs-ds",
                         bounds=[(lo/T, hi/T) for lo, hi in self.bounds],
                         options={"primal_feasibility_tolerance": 1e-10,
                                  "dual_feasibility_tolerance": 1e-10})
        require(result.success, f"HiGHS failed to find a witness: {result.message}")
        return result.x

    def verify(self, ticks, tolerance):
        # Exact integer substitution into the assembled inequalities.
        for k, (lo, hi) in enumerate(self.bounds):
            require(lo <= ticks[k] <= hi, f"Variable {k} outside its domain")
        for name, expr, scale in self.rows:
            lhs = sum(a*(T if k == -1 else ticks[k]) for k, a in expr.items())
            allowed = 0 if name in ("simplex", "reserve") else tolerance
            require(lhs >= -allowed*scale, f"Rounded witness fails {name}")


def solve_leaf(p, kind, corners, zero):
    lp = System()
    low = min(s for s, _ in corners)
    sheets = []
    offsets = []
    for _ in corners:
        table = {}
        for role in prices.ROLES:
            start = len(lp.bounds)
            fields = [lp.variable(*b) for b in p.bounds(kind, role)]
            plans, blocks = [], []
            for mode in prices.modes(kind, role):
                menu = p.menus[mode]
                indices = range(len(lp.bounds), len(lp.bounds)+len(menu))
                weights = [lp.variable(0, T) for _ in menu]
                total = sum(weights)
                lp.add("simplex", total-T, T)
                lp.add("simplex", T-total, T)
                # The four coordinates used as variables in own-plan tests.
                # The saved weights specify one mixture of all 14 coordinates.
                plans.append([Linear({k: v[col] for k, v in zip(indices, menu) if v[col]})
                              for col in (0, 1, 2, 5)])
                blocks.append(indices)
            table[role] = fields, plans
            offsets.append((range(start, start+len(fields)), blocks))

        def belief(role, grid_point):
            i, j = grid_point
            a, b = p.grid[i], p.grid[j]
            K, E, N = table[role][0][2:5]
            return a*K + (T-b)*E + (b-a)*N

        for left, x, right, y in p.grid_edges:
            lp.add("belief", belief(left, y)+belief(right, x), 2*T*T)
        sheets.append(table)

    for i, j in prices.pairs(range(len(corners)), 2):
        for role in prices.ROLES:
            def evaluate(a, b):
                return p.margins(kind, corners[a], role, *sheets[b][role], zero, low)

            for (name, x), (other, y) in zip(evaluate(i, j), evaluate(j, i), strict=True):
                require(name == other, "Mismatched price branches")
                scale = T*T*(2*T if name == "pure" else 1)
                if i == j:
                    lp.add(name, x, scale)
                elif name not in ("reserve", "receipt", "notification"):
                    # These three depend on the action alone. Their cross
                    # tests already follow from the two diagonal inequalities.
                    lp.add(name, x+y, 2*scale)

    values = lp.solve()
    q = [min(hi, max(lo, round(float(v)*T)))
         for v, (lo, hi) in zip(values, lp.bounds, strict=True)]
    actions = []
    for fields, blocks in offsets:
        q[fields[1]] = min(q[fields[1]], q[fields[0]])
        plans = []
        for block in blocks:
            for k in block:
                if values[k] <= 1e-13:
                    q[k] = 0
            used = sorted((k for k in block if q[k]), key=lambda k: (-q[k], k))
            require(1 <= len(used) <= 19, "Unexpected support size after rounding")
            q[used[0]] += T-sum(q[k] for k in used)
            require(q[used[0]] > 0, "Invalid normalized plan mass")
            plans.append([[k-block.start, q[k]] for k in used])
        actions.append([[q[k] for k in fields], plans])
    lp.verify(q, p.tol)
    n = len(prices.ROLES)
    return [zero, [actions[i:i+n] for i in range(0, len(actions), n)]]


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--pdf", type=Path, required=True, help="the paper with Appendix G")
    cli.add_argument("--out", type=Path, required=True, help="new directory for checks/")
    args = cli.parse_args()
    require(not args.out.exists() and not args.out.is_symlink(), "Choose a new output directory")
    parameters_json, words = printed_data(args.pdf)
    records = preorder(parameters_json, words)
    p = prices.Prices(parameters_json)
    p.check_menus()
    p.grid_edges = prices.grid_pairs()
    require(len(p.grid_edges) == 90, "Wrong number of belief tests")
    print("Read 69 vertices, menus 25/26/57, 13 trees and 694 price corners.", flush=True)
    count = 0
    for i, record in enumerate(records):
        if isinstance(record, int):
            continue
        count += 1
        try:
            records[i] = solve_leaf(p, *record)
        except ValueError as ex:
            raise ValueError(f"Leaf {count}: {ex}") from ex
        if count % 40 == 0 or count == 243:
            print(f"Solved and checked {count}/243 leaves.", flush=True)

    # No output until every leaf passes. Never reuse an existing directory.
    args.out.mkdir(parents=True, exist_ok=False)
    folder = args.out/"checks"
    folder.mkdir()
    files = {
        "clock.txt": " ".join(map(str, CLOCK)) + "\n",
        "parameters.json": json.dumps(parameters_json, sort_keys=True),
        "records.tsv": "".join(json.dumps(v, separators=(",", ":")) + "\n" for v in records),
    }
    for name, text in files.items():
        data = text.encode("ascii")
        with (folder/name).open("xb") as stream:
            stream.write(data)
        print(sha256(data).hexdigest(), name)
    print("Now run numbers/replay.py on this directory and then checker/budget.py.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, ImportError, subprocess.CalledProcessError) as exc:
        sys.exit(f"Cannot regenerate: {exc}")
