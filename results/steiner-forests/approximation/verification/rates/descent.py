"""Exact, cost-normalized node descent. Does not use a search solver."""

import json
import sys
from fractions import Fraction as F
from math import ceil
from pathlib import Path

if not __debug__:
    raise SystemExit("enable assertions")
c = json.loads(
    Path(
        sys.argv[1] if len(sys.argv) > 1 else Path(__file__).with_name("config.json")
    ).read_text()
)
T = 10**11
r, z, a, w, C, R, nu_s, K, omega, lm = [F(c[n], T) for n in "r z a w C R vmax K o lam".split()]
eps = F(1, 10**12)
step = F(1, 10**8)
budget = F(1, 10**6)
target = F(1, 10**6)
u = z * z
k = 1 - u
p = k / a
J = r * p
maximum = R * p
assert F(1, 2) < z < 1 and 1 < r <= R < 2 and (N := (1 - z) / step).denominator == 1
assert w <= 2 * u / p - 2 and 0 < w and C == w + 1
assert a < r - 1 and 2 * K < a and C > max(2 * omega, 1)
assert 1 <= nu_s <= 2 and F(1, 2) < p and maximum < min(1, 2 * p) and p + eps < 1
M = 2 + 2 / eps
assert M.denominator == 1
surcharge = 10**4 * eps + 6 * eps
assert surcharge < budget and lm <= 2
# The collision bound counts hits on an original signature.
B = 10**8 * M
eta = 1 / B
h = eta * eta
assert (slots := B / h).denominator == 1
Cmax = R * nu_s
err_collision = J * M * nu_s * Cmax / B
err_rounding = J * M * (1 + nu_s) * eta / 2
Tpay = 2 * u + 2 * (1 - z) / (1 - step) + 9 * step * k + budget + err_collision + err_rounding
gap = r - Tpay
assert gap > target
depth = ceil((2 - r) * (1 + p * B) / target)
assert (depth - 1) * target < (2 - r) * (1 + p * B) <= depth * target
print("r", r, "p", p, "z", z, "u", u, "N", N)
print("k", k, "J", J, "s_max p", maximum, "a", a, "w", w, "V", nu_s)
print("M", M, "B", B, "h", h, "slots", slots, "Cmax", Cmax, "depth", depth)
print("surcharge", surcharge, "budget", budget)
print("collision", err_collision, "rounding", err_rounding, "gap", gap, "nu", target)
print("gap minus nu", gap - target)
print("PASS arithmetic only")
