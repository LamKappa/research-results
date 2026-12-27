#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Read the signed table directly from paper.tex and check the finite certificate."""
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt
from pathlib import Path
from subprocess import run
import re
import sys


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def read_table(tex):
    require(tex.count(r"\label{tab:prices}") == 1, "wrong table count")
    body = tex.split(r"\label{tab:prices}")[1].split(r"\end{table}")[0]
    rows = body.split(r"\midrule")[1].split(r"\bottomrule")[0].strip().splitlines()
    data = []
    for k, line in enumerate(rows):
        match = re.fullmatch(r"(\d+)" + 6*r"\s*&\s*\$(-?\d+)\$" + r"\s*\\\\", line.strip())
        require(match, ("invalid row", k))
        values = list(map(int, match.groups()))
        require(values[0] == k and all(-10**10 <= x <= 0 for x in values[1:]), ("knot", k))
        data.append(values[1:])
    require(len(data) == 31, "expected 31 rows")
    def vector(name, length):
        labels = ",".join(name+"_"+str(i) for i in range(length))
        mark = "10^{10}("+labels+")&=("
        require(body.count(mark) == 1, "missing constant vector "+name)
        values = list(map(int,body.split(mark)[1].split(")")[0].split(",")))
        require(len(values) == length, "wrong number of constants")
        return values

    tax = vector("c",3)
    rent = vector("r",4)
    require(all(-10**10 <= x <= 0 for x in tax), "column charge")
    require(all(0 <= x <= 10**10 for x in rent), "band prices")
    tables = [{"E":[v[2*j] for v in data], "L":[v[2*j+1] for v in data],
               "tax":tax[j]} for j in range(3)]
    return dict(mesh=30,denominator=10**10,left_mask=728578,right_mask=759437,
                r=rent,tables=tables)


def flat(d):
    vals=[d['mesh'],d['denominator'],d['left_mask'],d['right_mask'],*d['r']]
    for t in d['tables']:vals+=t['E']+t['L']
    return ' '.join(map(str,vals))+'\n'
def triangle(d):
    def price(L,x):
        i=int(x)
        if i==30:return L[i]
        return (1-(x-i))*L[i]+(x-i)*L[i+1]
    def slack(u,v):
        return t['tax']*30-max(u,v)*price(t['E'],u)-(30-min(u,v))*price(t['L'],v)
    def check():
        for j,t0 in enumerate(d['tables']):
            nonlocal t
            t=t0
            for x in range(30):
                for y in range(30):
                    for m in [(x+1,y),(x,y+1)]:
                        a,b,c=(x,y),m,(x+1,y+1)
                        for v in (a,b,c):
                            yield slack(*v),j,x,y,m,v
                        for u,v in ((a,b),(b,c),(a,c)):
                            mid=(F(u[0]+v[0],2),F(u[1]+v[1],2))
                            yield 4*slack(*mid)-slack(*u)-slack(*v),j,x,y,m,(u,v)
    t=None
    n=0;smallest=None
    for item in check():
        n+=1
        if item[0]<0:raise ValueError(('triangle',item))
        if smallest is None or item<smallest:smallest=item
    if n!=32400:raise ValueError(n)
    return {'count':n,'minimum_scaled':str(smallest[0]),'where':str(smallest[1:]),'denominator':30*10**10}

def scalars(d):
    g, q, p, a = map(F,("0.175","0.36","0.025","0.515"))
    lo, hi = F(d["left_mask"],10**6), F(d["right_mask"],10**6)
    t = [F("0.03")]
    for _ in range(2):
        t.append((1+2*q)*t[-1])
    end = (1+2*q)*t[2]+2*p*t[0]
    require(lo <= 1-(a-end+t[0])/F("1.44"), "lower discount")
    require(hi >= 1-(a-end)/F("1.5"), "upper discount")
    beta = [t[0], t[1]-t[0], t[2]-t[1], 1-t[2]]
    den = d["denominator"]
    T = -sum(F(row["tax"],den) for row in d["tables"])
    R = sum(x*y for x,y in zip(beta,d["r"]))/den
    area, U = (a*a-end*end+t[0]**2)/2, g*sum(t)/2
    eta = hi*(3*g)*(3*q+p)/(4*d["mesh"]**2)
    require(R+eta-T >= 0, "signed rescaling")
    rad = 4*area*T
    floor = F(isqrt(rad.numerator*10**36//rad.denominator),10**18)
    require(floor**2 <= rad < (floor+F(1,10**18))**2, "square root")
    saving = floor-T/2+U-R-eta
    require(saving > F("0.0956195"), "saving")
    cap = F("1.5")-F("0.0956195")
    local = a+cap+(1-a)**2/cap
    require(local < F("2.0869"), "local charge")
    m, eps, gamma = 10**6, F(1,10**15), F(41739,20000)
    direct = F("2.0869")+3000*(m+1)*eps
    require(direct < gamma, "small boundary")
    rounds = 20000015826100000000000
    require(10*(m+1)-rounds*eps/2 == gamma, "recursion depth")
    result = gamma + 5*(gamma+1)/(2*m)
    require(result == F(16695661739,8000000000) < F("2.087"), "final factor")
    for name,value in [("area",area),("U",U),("T",T),("R",R),("eta",eta),
                       ("square root floor",floor),("saving lower bound",saving),
                       ("local",local),("direct",direct),("factor",result)]:
        print(name, value, flush=True)


def main():
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 -B check.py PATH_TO_COMPILED_GRID")
    paper = Path(__file__).resolve().parents[1]/"paper.tex"
    raw = paper.read_bytes()
    print("paper.tex SHA-256",sha256(raw).hexdigest(),flush=True)
    d = read_table(raw.decode("utf-8"))
    print("columns",triangle(d),flush=True)
    scalars(d)
    run([str(Path(sys.argv[1]).resolve())], input=flat(d), text=True, check=True)


if __name__ == "__main__":
    main()
