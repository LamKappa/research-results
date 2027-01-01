#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Exact final allowances for the 1.6563 Steiner Forest proof.

This calculation complements the original arithmetic replay. It uses neither
the earlier 120_sigma diagnostic nor a numerical solver.
"""
import argparse
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path


def check(ok, message):
    if not ok:
        raise SystemExit(f"FAIL {message}")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--replay", type=Path, help="replay.json beside the generated checks/ directory")
    report = cli.parse_args().replay

    # Decision inequality, purchase updates and the common response.
    eps, delta, nu, h = map(F, ("1e-24", "1e-10", "1e-6", "1e-8"))
    r, a, w, R, V = map(F, ("1.6563", ".652336", ".264747", "2.052", "1.30"))
    p = 2/(2*a+2+w)
    u = 1-p*a
    check(2*u == (2+w)*p, "cancellation")
    scale = 268435456000000
    sigma = F(805336, scale)
    B, J = 10**15, 10**32
    omega = 2*(F(10, B) + F(10*B, J))
    check(omega == F("2.02e-14"), "closure scan")

    # The group error 10/l <= 10 eps is separate from changing the closed set.
    pure = 10**6*eps + 100*sigma
    early = sigma
    mixed = 10**5*eps + 40*sigma
    structural = pure + early + mixed + 910*eps + delta + 10*eps
    check(structural == 1100920*eps + 141*sigma + delta <= F("8e-7"), "141 sigma")
    average = F("8e-7") + 10*eps + 10**14*(3*eps)
    check(average <= F("9e-7"), "closed set and missing rows")
    beta = F("9e-7") + sigma + omega
    rounding = p*(r*r*eps**2/2 + r*eps/10 + eps*(V**2+V)/4)
    check(rounding <= 5*eps, "price rounding")
    paid = p*beta + 5*eps
    check(paid < nu, "response budget")

    # Upper bound the stopping coefficient using a lower bound on (1-h)^N.
    # Round down to 54 places at the end of each squaring step.
    grid = 10**54

    def lower(j):
        if not j:
            return F(1)
        z = lower(j//2)**2 * (1-h if j % 2 else 1)
        return F((z*grid)//1, grid)

    N, mu = 62152656, F(".940454003")
    stop = 1-lower(N)+20*N*h*h
    zeta = p*r*(R*V**2+(1+V)/2)/10**8
    check(stop < F(".462877"), "stopping coefficient")
    slack = r-nu-F(".462877")-2*mu*u-mu*(nu+zeta)
    check(slack > 0, "combined decision")
    check(19258036455460*nu >= (2-r)*(1+p*10**8), "depth multiplier")

    if report:
        data = json.loads(report.read_text(encoding="utf-8"))
        for name in ("clock.txt", "parameters.json", "records.tsv"):
            digest = sha256((report.parent/"checks"/name).read_bytes()).hexdigest()
            check(digest == data["hashes"][name], f"replay input {name}")
        check(F(data["static"]["sigma"]["rational"]) == sigma, "replay tolerance")
        prices = data["price"]
        check(prices["leaves"] == 243 and prices["counts"]["eligible"] == 6768,
              "replay coverage")
        exact = prices["exact"]
        check(exact["checks"] == 1106446, "replay test count")
        check(F(exact["minimum"]["rational"]) > -F(805306, scale), "replay minimum")
        print("PASS replay input hashes, coverage and minimum")
    for label, value in [("structural upper bound", structural), ("mean upper bound", average),
                         ("separate response loss", sigma+omega), ("p beta + 5 eps", paid),
                         ("decision slack using 0.462877", slack)]:
        print(f"{label} = {value}")
    print("PASS final budget")


if __name__ == "__main__":
    main()
