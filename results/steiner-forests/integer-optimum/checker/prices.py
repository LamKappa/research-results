# SPDX-License-Identifier: Apache-2.0
"""Integer coefficients for the local tests in A Deterministic 1.6563-
Approximation for Steiner Forest. Adapted from the original price search.

T ticks represent one. Opposing menu maxima are computed before polarization,
with costs rounded up and allowances down on the T**2 grid. The replay checks
the final actions against the paper's inequalities using exact fractions.
"""
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement as pairs, product
from typing import NamedTuple

T = 268435456000000
PRIORITY = (1, 4, 5)
ROLES = [(absent, i, j) for absent in (False, True)
         for i, j in pairs(range(4), 2)]


def ceil_div(a, b):
    return -((-a)//b)


class Plan(NamedTuple):
    c: int
    x: int
    y: int
    z: int
    L: int
    D: int
    J: int
    bias: int  # lambda
    u: int     # u'
    ell: int
    rho: int
    d1: int
    d2: int
    far: int   # rho+


class Prices:
    def __init__(self, config):
        self.__dict__.update(config)
        self.C = T + self.w
        self.b = T - self.b3 - T//100000
        self.beta = T - self.Q - self.o
        self.ordinary = list(map(Plan._make, self.menus["n"]))
        self.priority = list(map(Plan._make, self.menus["o"] + self.menus["c"]))
        self.all = self.ordinary + self.priority
        self.Gmax = max(self.G(v.c) for v in self.all)

    def check_menus(self):
        """The exact restrictions preceding the local monetary tests."""
        a, rate = F(self.a, T), F(self.rate, T)
        for mode, menu in self.menus.items():
            if [0, self.doc+self.ex]+[0]*12 not in menu:
                raise ValueError("Missing default plan")
            for index, row in enumerate(menu):
                c, x, y, z, L, D, J, lam, u, ell, rho, d1, d2, far = (F(k, T) for k in row)
                B, t = (a+c)/2, y-z-u-ell
                G = max(B+rate/2, 2*B+rate-2*a/3, 3*B/4+rate, 3*B/2+2*rate-2*a/3, rate)
                ok = (
                    -a/2 <= c <= F(self.K, T) and B*T >= self.doc
                    and self.active <= (x+y)*T <= self.o and t >= 4*lam
                    and G <= F(446729640428173, 805306368000000)
                    and min(x, y, z, L, J, u, ell, rho, lam) >= 0 and max(L, J) <= F(1, 3)
                    and 0 <= D <= 3 and min(x+D/2, x+D) >= c and D >= (z+u+ell)/2+far
                    and z <= min(F(".21"), F(self.r*self.floorv, T*T))
                    and self.C-2*self.o >= z*T/2 and rho <= min(ell/6, z/2)
                    and rho <= far <= min(ell/3, z/2) and abs(d1) <= B/6 and 0 <= d2 <= B/6
                    and (2*x+t+u+4*ell/3)*T <= 2*self.o
                    and (mode == "c" or not any((z, L, J, lam, ell, rho, d1, d2, far)))
                    and (mode != "n" or (c >= 0 and y == 0))
                )
                if not ok:
                    raise ValueError(f"Invalid menu vertex {mode}[{index}]")

    def G(self, c):
        a, t = self.a, self.rate
        return max(ceil_div((a+c+t)*T, 2), ceil_div(a*T, 3)+(c+t)*T,
                   ceil_div(3*(a+c)*T, 8)+t*T, ceil_div((a+9*c)*T, 12)+2*t*T, t*T)

    @cache
    def peaks(self, s, priority):
        # Twice the share l is 0, 1 or 2. Use the same vertex in every term.
        retained = [max(T*(v.c if share else max(v.c, 0)) + (s-T)*v.x
                        + (0 if priority else s*v.y) - share*T*v.D//2
                        for v in self.all) for share in range(3)]
        senior = [max(self.G(v.c) + max(0, (s-T)*v.x+s*v.y)
                      - (0 if wide else min((v.y-v.z+v.u+v.ell)*T//4, v.D*T//2))
                      for v in self.all) for wide in (False, True)]
        return retained, senior

    @cache
    def mixed(self, s, priority, f, signal):
        """The two M_h and the known three-owner bound."""
        retained, senior = self.peaks(s, priority)
        best = [-8*T*T]*2
        for m, e, j, wide in product(range(3), range(2), range(3), range(2)):
            if j > m or m+e > 2:
                continue
            share = 0 if wide or not j else (1 if j == 2 or e else 2)
            eta = (self.K if wide else -(self.doc+self.ex) if share == 2 and signal else 0)*T
            free = 2-e-j
            request = e or m == 2 or (m and priority)
            peak = max(0, senior[wide]-self.Gmax if e else 0,
                       retained[share]-eta if j else 0, s*self.d if free else 0)
            base = self.Gmax if e else (self.a if m == 2 else self.phi)*T
            regular = base + j*eta + peak - self.b*s - (self.b3*s if request else 0)
            adjustment = 2*f*self.K if wide and j == 2 else j*eta
            tracks = free*self.due*T - self.b3*s
            if not request:
                tracks = max(tracks, (free-1)*self.due*T)
            irregular = (self.doc*T if j else 0) + adjustment + tracks
            best[wide] = max(best[wide], max(regular, irregular)-free*self.d*T)
        extra = self.Gmax - self.fees["sr"]*T
        triple = max((self.K+self.doc)*T,
                     max(self.K*T, ceil_div(2*self.K*T, 3)+extra)
                     + self.a*T - (self.b-self.o)*s)
        return *best, triple

    def outside(self, v, q2, f, capped, low, eligible):
        """T_q. q2 = 2 q T, and low is the fixed minimum price of the cell."""
        a, z, ell, rho = self.a+v.c, v.z, v.ell, v.rho
        if capped:
            val = ceil_div(2*(a+2*v.L)*T + q2*(z-2*rho), 4)
            if q2 == 2*T:
                val = max(val, ceil_div((a+2*v.J-2*rho)*T, 2))
            return val

        bonus = min(z*T//2, ell*T//6+low*z//4) - rho*T
        extra = min(v.far*T, ell*T//6+(self.portion*low*z)//(4*T)) - rho*T
        strong = ell*T//6 + ((2*T-self.portion)*low*z)//(4*T) - rho*T
        other = ell*T//6 + low*z//4 - rho*T
        bridge = ell*T//6 + z*T - rho*T
        boundary = z*T//2 - rho*T
        C = ceil_div(a*T, 3)
        A1 = max(ceil_div(a*T, 4), C-strong, C-v.d1*T-other, C+2*v.d2*T-bridge)
        A2 = max(C-v.d1*T, C+2*v.d2*T)
        if not eligible:
            A1 = max(A1, C+2*v.d1*T-boundary, C-v.d2*T-boundary)
            A2 = max(A2, C+2*v.d1*T)
        paired = ceil_div((a-2*v.J-2*v.bias)*T, 2)
        B1, B2 = max(A1, paired-bonus), max(A2, paired)
        E1, E2 = A1, A2
        if not eligible:
            E1 = max(E1, ceil_div((a-2*v.L-2*z+2*rho)*T, 2))
            E2 = max(E2, ceil_div((a-2*v.L-z)*T, 2))
        if min(bonus, extra) < 0 or B1 > B2 or E1 > E2:
            raise ValueError("Invalid single/nonsingle price bounds")

        m2 = min(q2, 2*f)
        need = max(ceil_div((2*f-m2)*B1+m2*B2, 2*T) + v.bias*min(q2-T, f),
                   ceil_div((2*f-m2)*E1+m2*E2, 2*T))
        if q2 == 2*T:
            need = max(need, ceil_div(f*(a+2*v.J), 2))
        return need - rho*T - (max(0, q2-2*f)*extra)//(2*T)

    @cache
    def pure(self, s, f, capped, low, eligible):
        bounds = []
        for j in (1, 2):
            bound = max(ceil_div(2*self.a*T, 3)+(s-j*T)*self.d,
                        ceil_div(self.a*T, 2) + max(ceil_div(f*v.c, 2)+(s-j*T)*v.x
                                                    for v in self.ordinary))
            bounds.append((2*T*(j-1), bound))
        for q2 in (0, T, T+f, 2*T, 2*f):
            plus = max(0, q2-T-f)
            costs = []
            for v in self.priority:
                t = v.y-v.z-v.u-v.ell
                core = ceil_div(2*(2*(s-T)-q2)*v.x + 4*s*(v.y-v.z)
                                - 2*(T+plus)*t - (2*T+q2)*(v.u+v.ell), 4)
                inner = ceil_div(f*(self.a+v.c), 2)
                outer = self.outside(v, q2, f, capped, low, eligible)
                costs.append(core + max(inner, outer+s*v.z))
            bounds.append((q2, max(costs)))
        return bounds

    def bounds(self, kind, role):
        """The five action fields and the early coefficients in printed order."""
        absent, i, j = role
        eligible = not absent and (kind < 2 or kind == 2 and j > 0)
        hi = 0 if kind in (3, 5) else self.vmax
        yield (self.floorv if eligible else 0), hi
        yield 0, hi if kind == 1 else 0
        yield from [(-5*T, 5*T)]*3
        if kind == 1 and not absent:
            for second, branch, _ in schedules(i):
                if branch == 2:
                    yield 0, self.offer[i]
                yield 0, self.beta + (0 if second else self.t-self.active)
                yield 0, self.t if second else self.active
                if second:
                    yield 0, self.o-self.t

    def margins(self, kind, point, role, fields, plans, zero, low):
        """Evaluate this price corner against one corner's unknown actions."""
        s, f = point
        absent, i, j = role
        priority = kind in PRIORITY
        flex = kind == 1 and not absent
        sends = i > 0 and not absent
        r, K, w = self.r, self.K, self.w*T
        v, vt, known, early, neither = fields[:5]
        yield "reserve", T*(v-vt)

        # Four unit vectors in the early-row simplex. One set of coefficients
        # is shared by all four tests of the same branch.
        g = 0 if absent else self.offer[i]
        gp = self.offer[j]
        dx = s-f if flex else 0
        values = iter(fields[5:])
        choices = schedules(i) if flex else [(0, 0, 0)]
        rate = s - ceil_div(self.R*f, T)
        for second, branch, alt_G in choices:
            alpha = next(values) if branch == 2 else 0
            G = next(values) if flex else 0
            A = next(values) if flex else 0
            U = next(values) if second else 0
            grant = (T if branch else s) if flex else min(T, s)
            one = (r-s)*v - gp*T + g*grant - early*T + alpha*(rate-T)
            yield "S", one - (0 if alt_G else T-dx)*G - (T+f)*(A+U)
            via = g*(2*T if branch else min(2*T, s)) + alpha*(rate-2*T)
            other = g*(2*T if branch == 1 else grant) + alpha*(rate-T)
            base = w - s*v - early*T + (2*T if alt_G else dx)*G + (T-f)*A
            yield "V", base + via + (T-f)*U
            yield "O", base + other + 2*(self.o-self.t)*T - (T+f)*U
            wide = w + self.C*T - early*T - s*v - f*A - (T+f)*U
            yield "N", (wide + (0 if alt_G else dx)*G
                        + (g*s if flex and not branch else 0) + alpha*rate)
        if next(values, None) is not None:
            raise ValueError("Unconsumed early coefficient")

        if not absent:
            H1 = (s-T)*T + (r-s)*v - known*T
            H2 = w + s*(T-v) - known*T
            for idx, (c, x, y, D) in enumerate(plans):
                yield "receipt", r*v-T*D
                if idx == 0:
                    if j:
                        yield "notification", r*v + T*(x-c-self.doc-self.ex)
                    yield "single", H1 - (s-T)*x + f*c - self.a*T
                yield "nonsingle", H2 - (s-2*T)*x + T*y + f*c - self.a*T
            secure = kind < 2 or kind == 2 and j > 0
            for q2, bound in self.pure(s, f, kind == 3, low, secure):
                yield "pure", (2*T-q2)*H1 + q2*H2 - 2*T*bound

        pair, wide, triple = self.mixed(s, priority, f, i > 0)
        P2 = w + (r//3-s)*v + (r*(T-f)//T-r//3)*vt
        plus = w + self.C*T - s*v - ceil_div(r*f, T)*vt
        yield "known pair", P2 - known*T - pair
        yield "known wide", plus - known*T - wide
        yield "unknown pair", P2 - neither*T + (T-gp+(self.ex if sends else -self.doc))*T
        # The three alternatives for P_+ must be polarized separately.
        relief = 0 if not priority or zero else (T-self.o)*rate
        yield "wide 0", plus - neither*T + (T-self.Q)*T
        yield "wide 1", plus - neither*T + (T-self.Q-self.doc)*T - K*f + relief
        yield "wide 2", plus - neither*T + relief - (0 if sends else self.doc*T+K*f)
        P3 = w + self.C*T + (r//3-s)*v
        yield "known triple", P3 - known*T - triple
        yield "unknown triple", P3 - neither*T - ceil_div(2*K*T, 3) + (T-self.Q-self.doc)*T
        for width, n, credit in ((4, 3, 0), (4, 4, r//3), (5, 5, 0)):
            amount = w + (width-2)*self.C*T + (credit-s)*v
            yield "large", amount - known*T - n*K*T - max(self.doc*T, self.a*T-(self.b-self.o)*s)
            yield "unknown large", amount - neither*T - (n-1)*K*T - credit*v - self.doc*T


def schedules(i):
    return product(range(2), range(3 if i else 1), range(2))


def modes(kind, role):
    absent, i, _ = role
    if absent:
        return ""
    if kind in PRIORITY:
        return "co" if i and kind == 1 else "oo"
    return "n"


def grid_pairs():
    """Use the original grid weights. Only the action index saturates."""
    def lookup(absent, point):
        return absent, min(point[0], 3), min(point[1], 3)

    edges = set()
    for i, j in pairs(range(4), 2):
        for middle in ((i, j+1), (i+1, j)):
            if middle[0] > middle[1]:
                continue
            for a, b in pairs(((i, j), middle, (i+1, j+1)), 2):
                for absent in (False, True):
                    edges.add((lookup(absent, a), a, lookup(absent, b), b))
    return sorted(edges)
