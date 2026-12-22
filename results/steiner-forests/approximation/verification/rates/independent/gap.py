"""Exact normalized fee and recursion arithmetic. Uses the supplied error bounds as hypotheses."""

import json
from fractions import Fraction as F
from hashlib import sha256
from math import ceil
from pathlib import Path

if not __debug__:
    raise RuntimeError("assertions required")
base = Path(__file__).resolve().parents[1]


def bind(path, h):
    assert sha256((base / path).read_bytes()).hexdigest() == h, path


bind("config.json", "ee194f6fc7e535694a8bcbf1ca1214d27fc54ab303fbd3a46586bbbd8fcac3ef")
cfg = json.loads((base / "config.json").read_text())
params = {k: F(v, 10**11) for k, v in cfg.items() if k != "menus"}
r = F(33567, 20000)
V = F(13, 10)
mu = F(4, 25)
R = r + mu
z = F("0.79861784")
a = F("0.67726158251")
u = z * z
p = (1 - u) / a
w = params["w"]
C = w + 1
eps = F(1, 10**12)
step = F(1, 10**8)
nu = F(1, 10**6)
budget = nu
J = r * p
M = 2 + 2 / eps
B = 10**8 * M
eta = 1 / B
slots = B / eta**2
Cmax = V * R
for key, val in {"r": r, "R": R, "vmax": V, "mu": mu, "z": z, "a": a, "C": C}.items():
    assert params[key] == val
assert C >= max(1, 2 * params["o"]) and 2 * params["K"] < a < r - 1 and C == 1 + w
assert 0 < w <= 2 * u / p - 2 and F(1, 2) < p < 1 - eps and r < R < min(2, 1 / p)
assert 0 < params["d"] <= params["o"] < params["b"] and 0 < params["t"] <= params["o"]
assert 0 < params["floorv"] <= V and params["b"] == 1 - params["b3"] - F("0.00001")
assert 10**4 * eps + 6 * eps < budget and (1 - z) / step == 20138216
assert M.denominator == B.denominator == slots.denominator == 1
# First bound sum_i v_i y_i <= V Y. Direct measured-row collision factor kappa=1.
# The two variance allowances contribute J M V eta/2 and J M eta/2.
collision = J * V * Cmax / F(10**8)
initial = J * M * V * eta / 2
final = J * M * eta / 2
other = 2 * u + 2 * (1 - z) / (1 - step) + 9 * step * (1 - u) + budget
margin = r - other - collision - initial - final
assert margin > nu and margin == F(
    782328455096660600380189333469354933, 211644242417932554656250000000000000000000
)
depth = ceil((2 - r) * (1 + p * B) / nu)
assert (
    depth == 34404638728046247189885449
    and (depth - 1) * nu < (2 - r) * (1 + p * B) <= depth * nu
)
print("r,R,p,J,pR", r, R, p, J, p * R)
print("w slack", 2 * u / p - 2 - w, "a slack", r - 1 - a, "Cmax", Cmax)
print("N,M,B,h,slots", (1 - z) / step, M, B, eta**2, slots)
print("collision,initial variance,final variance", collision, initial, final)
print("margin", margin, "margin minus target", margin - nu)
print("depth", depth)
print("PASS exact arithmetic")
