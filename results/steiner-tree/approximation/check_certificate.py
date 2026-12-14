#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the finite inequality in A 1.385-Approximation for Steiner Tree.

Python 3.10+, standard library only. Run this file next to formal/.
This script reads the data declarations in the supplied source format.
It reconstructs all rows from the mathematics, checks the serialized
bank and traverses the proof tree using separate signed dot products.
It does not run any code from its input files or call a solver.
"""
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent / "formal" / "ST"
D = 3519823507200
W = 10**12
B = (-500, 1686724, -32196, -451891, -675063, -952971,
     -1253605, -1475381, -1677901, -2001858, -2185390, -2340674)
R, T = 218772100, 12491160
COORDS = [(1, 0), (1, 1)] + [(h, s) for h in range(2, 13) for s in range(4)]
START = (1 << 799) + (1 << 31) - 1


def require(ok, message):
    if not ok:
        raise ValueError(message)


@lru_cache(None)
def harmonic(t):
    return sum((F(1, j) for j in range(1, t+1)), F(0))


@lru_cache(None)
def tax(d, t):
    if t <= 3:
        return F(0)
    return F(t-2, t-2+d) * (tax(d, t-1) + F(1, t*(t-1)))


def fan(n):
    """First side, then the chosen chain on each side, in that order."""
    side = n // 4
    y = side + 2 * (n // 2 % 2)
    z = 1 - side + 2 * (n % 2)
    return side, y, z, y ^ 2, z ^ 2


def gains(k, h, s):
    prices = []
    for n in range(12):
        star = n >= 8
        side, y, z, _, _ = fan(2*(n-8) if star else n)
        if h == 1:
            price = harmonic(k+1+star)-1 if side == s else F(star, 2)
        elif y == s:
            price = harmonic(h+k+star) - harmonic(h-1)
        elif z == s and not star:
            price = F(1, h)
        else:
            price = F(0)
        prices.append(price)
    mean = sum(prices[:8]) / 8
    return [mean - value for value in prices]


def adjustments(n, i, j, h, s):
    side, y, z, x, u = fan(n)
    d = 3+i+j
    p = int(h == 1 and s == side)
    q = int(h == 1 and s != side)
    l, r, X, U = (int(h >= 2 and s == k) for k in (y, z, x, u))
    h = max(h, 2)
    a = F(p, 2) + q
    g = F(l, h*(h+1))
    slide = F(p-q, 2) + F(l, h) - F(r, max(3, h))
    m = a + F(r, h-1) - F(X, min(i+1, h-1))
    n0 = a + F(l, h) - F(U, min(j+1, h-1))
    alt = g + F(r, h-1) - F(U, min(j+1, h-1))
    fee = r * tax(d, h)
    terms = (g, slide, m, n0 + F(r, h*(h-1)), n0, alt)
    return [(v-fee)/(d+int(k == 1)) for k, v in enumerate(terms)]


def column(h, s):
    a, b = gains(1, h, s), gains(3, h, s)
    col = a + b + [v-a[0] for v in a[1:8]]
    for i in range(4):
        for j in range(4):
            for n in range(8):
                col.extend(a[n] + v for v in adjustments(n, i, j, h, s))
    col.append(F(0))
    require(len(col) == 800, "column length")
    require(all(D % v.denominator == 0 for v in col), "denominator")
    return [int(v * D) for v in col]


def matrix():
    cols = [column(*x) for x in COORDS]
    cols.append([-D if i < 12 or 31 <= i < 799 else 0 for i in range(800)])
    cols.append([-D if 12 <= i < 24 else 0 for i in range(800)])
    rhs = [B[h-1] for h, s in COORDS] + [-R, -T]
    return list(zip(*cols)), [v * D * (W // 10**9) for v in rhs]


def read(path):
    return (ROOT / path).read_text(encoding="utf-8")


def bank(rows, target):
    # Read the binary decision tree for bank, checking its test points.
    data, trailer = read("Bank.lean").split("def packet : Data := ", 1)
    body = data.split("def bank (j : Nat) : Nat :=", 1)[1]
    i = 0

    def find_row(lo, hi):
        nonlocal i
        if hi == lo+1:
            m = re.compile(r"\d+").match(body, i)
            require(m, "bank entry")
            i = m.end()
            return [int(m[0])]
        m = re.compile(r"\(if j < (\d+) then ").match(body, i)
        require(m and lo < int(m[1]) < hi, "bank comparison")
        i = m.end()
        cut = int(m[1])
        a = find_row(lo, cut)
        require(body.startswith(" else ", i), "bank branch")
        i += len(" else ")
        b = find_row(cut, hi)
        require(body.startswith(")", i), "bank parenthesis")
        i += 1
        return a + b

    body = body.strip()
    values = find_row(0, 800)
    require(i == len(body), "unparsed bank data")
    radix = 1 << 92
    bias = 1 << 43
    high = radix // 2
    for row, actual in zip(rows, values, strict=True):
        require(all(abs(q) <= bias for q in row), "shifted coefficient")
        expected = 1 + sum((bias+q) * radix**k for k, q in enumerate(row, 1))
        require(expected == actual, "packed bank")
    mask = sum(high * radix**k for k in range(1, 49))
    digits = [high-W*bias-q for q in target]
    require(all(0 <= x and x+2*W*bias < radix for x in digits), "carry")
    offset = sum(x * radix**k for k, x in enumerate(digits, 1))
    require(list(map(int, re.findall(r"\d+", trailer))) == [offset, mask], "packet")


def encode_children(mask, a, k):
    return mask | ((3 if k == 4 else 1) << (31+6*a+k))


def check_leaf(word, mask, rows, target):
    weights = []
    while word:
        word, code = divmod(word, 1 << 50)
        w, i = divmod(code, 1024)
        require(i < 800 and mask & (1 << i), "unavailable row")
        weights.append((w, rows[i]))
    require(len(weights) <= 18 and sum(w for w, _ in weights) == W, "weight sum")
    # No packing or unsigned comparison here.
    margins = [sum(w * row[j] for w, row in weights) - b
               for j, b in enumerate(target)]
    gap = min(margins)
    require(gap >= 0, "dot product")
    return len(weights), gap


def forest():
    parts = {}
    pat = re.compile(r"theorem (leaf\d+) : Certifies packet (\d+) := by\n"
                     r"  refine ⟨(.+), \?_⟩\n  decide \+kernel")
    for j in range(66):
        text = read("Verified/Cases%03d.lean" % j)
        found = pat.findall(text)
        require(found and len(found) == text.count("theorem leaf"), "case format")
        for name, mask, word in found:
            require(name not in parts, "duplicate name")
            parts[name] = (int(mask), word)
    text = read("Checked.lean")
    pat = re.compile(r"theorem (step\d+) : Certifies packet (\d+) :=\n"
                     r"  split_proof (\d+) (\d+) \(by decide\)((?: (?:step|leaf)\d+){5})\n")
    for name, mask, same, action, children in pat.findall(text):
        require(name not in parts and mask == same, "step name or mask")
        parts[name] = (int(mask), "(split "+action+children+")")
    require(len(parts) == 3669+917 and text.count("theorem step") == 917, "block count")
    require("theorem table_checked : Certifies packet start := step916" in text, "root")
    return parts


def verify_tree(parts, rows, target):
    seen, unique = set(), set()
    leaves = forks = max_depth = max_size = 0
    smallest = None
    lexeme_pattern = re.compile(r" *(\(|\)|\.?split|\.done|\d+|(?:step|leaf)\d+)")

    def block(name, mask, depth):
        require(name in parts and name not in seen, "block reused or absent")
        seen.add(name)
        expected, data = parts[name]
        require(mask == expected, "block authorization")
        pos = 0

        def take():
            nonlocal pos
            t = lexeme_pattern.match(data, pos)
            require(t, "unexpected input")
            pos = t.end()
            return t[1]

        def walk(active, level):
            nonlocal leaves, forks, max_depth, max_size, smallest
            thing = take()
            if thing.startswith(("leaf", "step")):
                block(thing, active, level)
                return
            require(thing == "(", "tree")
            tag = take()
            if tag == ".done":
                code = int(take())
                size, gap = check_leaf(code, active, rows, target)
                smallest = gap if smallest is None else min(gap, smallest)
                leaves += 1
                unique.add(code)
                max_size = max(max_size, size)
                max_depth = max(max_depth, level)
            else:
                require(tag in ("split", ".split"), "case tag")
                a = int(take())
                require(0 <= a < 128, "action number")
                forks += 1
                for k in range(5):
                    walk(encode_children(active, a, k), level+1)
            require(take() == ")", "tree parenthesis")

        walk(mask, depth)
        require(pos == len(data), "extra tree material")

    block("step916", START, 0)
    require(len(seen) == len(parts), "unused block")
    require((forks, leaves) == (20214, 80857), "tree size")
    require((len(unique), max_depth, max_size) == (69254, 18, 18), "tree profile")
    print("branches, leaves, distinct codes:", forks, leaves, len(unique))
    print("max depth, max pairs, inequalities:", max_depth, max_size, leaves*48)
    print("smallest integer margin (units 1/(DW)):", smallest)


def constants():
    require(4*R+10*T == 10**9 and 4*(R+T) <= 10**9, "rates")
    prefix = [F(0)]
    for h, b in enumerate(B, 1):
        prefix.append(prefix[-1] + F(b, 10**9 * 2**max(0, h-2)))
    tail = (F(B[-1], 10**9) - F(2, 156)) / 2**10
    limit = prefix[-1] + tail
    gamma = F(1306, 10**6)
    require(min(prefix[2:]) >= limit > gamma, "tail constant")
    for h in range(1, 5):
        require(prefix[max(0, h-3)] + F(1, 2**h*(h+1)) >= gamma, "shallow case")
    # ln(4) = 4 atanh(1/3). Drop the odd divisor in the remaining terms.
    upper = sum(F(4, (2*i+1)*3**(2*i+1)) for i in range(12)) + F(9, 2*3**25)
    require((upper-gamma) * F(1000001, 999999) < F(138499114, 10**8) < F(277, 200),
            "final constant")
    print("all-depth lower constant:", limit)


def negative_controls(parts, rows, target):
    mask, text = parts["leaf0"]
    word = int(re.fullmatch(r"\(\.done (\d+)\)", text)[1])
    require(word % 1024 == 1 and (word >> 10) % (1 << 40) == 6634399524,
            "control position")
    check_leaf(word, mask, rows, target)
    # The third control has an authorized row and the correct total
    # weight. The zero row cannot dominate the positive level-2 target.
    for candidate, active, message in [
        (word-1024, mask, "weight sum"),
        (word, mask & ~2, "unavailable row"),
        ((W << 10) + 799, START, "dot product"),
    ]:
        try:
            check_leaf(candidate, active, rows, target)
        except ValueError as exc:
            require(str(exc) == message, "unexpected control failure")
        else:
            raise ValueError("accepted corrupt control")
    print("negative controls rejected: weight, authorization, dominance")


if __name__ == "__main__":
    rows, target = matrix()
    bank(rows, target)
    print("matrix checked: 800 x 48")
    data = forest()
    verify_tree(data, rows, target)
    constants()
    negative_controls(data, rows, target)
    print("PASS (finite certificate and constants)")

