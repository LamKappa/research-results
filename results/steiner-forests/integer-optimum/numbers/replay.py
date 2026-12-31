#!/usr/bin/env python3
"""Independent C21 certificate verification. Python 3.10+, standard library only.

No project source modules are loaded. Values for costs and all 14 plan coordinates
are Fractions. The file format alone uses integer ticks. Supports intentionally
invalid controls in memory. The clock uses alternating binomial tails.
"""
import argparse
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
import itertools
import io
import json
import math
from pathlib import Path
from typing import NamedTuple

T = 10**6 * 2**28
ZERO = F()
ONE = F(1)
HALF = F(1, 2)
H = F(1, 10**8)
NU = F(1, 10**6)
C21 = Path(__file__).resolve().parent


class Reject(Exception):
    pass


def check(ok, reason, *extra):
    if not ok:
        raise Reject((reason,) + extra)


def integer(x):
    check(type(x) is int, 'expected integer', x)
    return x


def tick(x):
    return F(integer(x), T)


def nodup(pairs):
    d = dict(pairs)
    check(len(d) == len(pairs), 'duplicated parameter')
    return d


def decimal(x, nd=22, upwards=False):
    scale = 10**nd
    num = math.ceil(x*scale) if upwards else math.floor(x*scale)
    return f"{'-' if num < 0 else ''}{abs(num)//scale}.{abs(num)%scale:0{nd}}"


def interval(lo, hi, nd):
    return [decimal(lo, nd), decimal(hi, nd, True)]


def ratio(q):
    return {'rational': str(q), 'bracket': interval(q, q, 24)}


def tostr(item):
    if isinstance(item, (list,tuple)):
        return [tostr(x) for x in item]
    if isinstance(item, F):
        return str(item)
    return item


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


@dataclass(frozen=True)
class Enclosure:
    lo: F
    hi: F

    def __post_init__(self):
        check(self.lo <= self.hi, 'inverted interval')

    def __neg__(self):
        return Enclosure(-self.hi, -self.lo)

    def __add__(self, b):
        b = promote(b)
        return Enclosure(self.lo+b.lo, self.hi+b.hi)

    __radd__ = __add__

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return (-self) + b

    def __mul__(self, b):
        b = promote(b)
        products = [x*y for x in (self.lo,self.hi) for y in (b.lo,b.hi)]
        return Enclosure(min(products),max(products))

    __rmul__ = __mul__

    def __truediv__(self, b):
        b = promote(b)
        check(b.lo > 0, 'nonpositive divisor')
        return self * Enclosure(ONE/b.hi, ONE/b.lo)

    def bounds(self, n=42):
        return interval(self.lo,self.hi,n)


def promote(x):
    return x if isinstance(x, Enclosure) else Enclosure(F(x), F(x))


def clock_power(n):
    # sum_i (-1)^i binomial(n,i)*h^i; ratio of successive magnitudes <= n*h < 1
    check(n >= 0 and n*H < 1, 'clock power arguments', n)
    upper = sum((math.comb(n, j)*(-H)**j for j in range(45)), ZERO)
    lower = upper - math.comb(n, 45)*H**45
    return Enclosure(lower, upper)


class Plan(NamedTuple):
    c: F
    x: F
    y: F
    z: F
    L: F
    D: F
    J: F
    bias: F
    u: F
    ell: F
    rho: F
    d1: F
    d2: F
    rhoPlus: F

    def tail(self):
        return self.y - self.z - self.u - self.ell


def down(z):
    return F(math.floor(z*T*T),T*T)


def up(z):
    return -down(-z)


def exact(z):
    return z


class Contract:
    def __init__(self,q):
        keys = 'B1 B2 K Q R a active b3 d d1 doc due ex ext fee floorv o phi portion r rate t tol unit vmax w y1'.split()
        check(set(q) == set(keys) | {'fees','grid','menus','offer','root','sat'}, 'parameter schema')
        for k in keys:
            setattr(self,k,tick(q[k]))
        self.start = integer(q['root'])
        self.sat = integer(q['sat'])
        self.p = tuple(map(tick,q['grid']))
        self.A = tuple(map(tick,q['offer']))
        self.sr = tick(q['fees']['sr'])
        self.menu = {k:tuple(Plan(*map(tick,row)) for row in rows) for k,rows in q['menus'].items()}
        self.plans = sum((self.menu[k] for k in 'noc'), ())
        self.C = 1+self.w
        self.L = 2*self.a/3
        self.b = 1-self.b3-F('.00001')
        self.beta = 1-self.Q-self.o
        self.sigma = self.tol+F(30,T)
        self.p0 = 2/(2*self.a+2+self.w)
        self.k0 = self.a*self.p0
        self.u0 = 1-self.k0
        self.gmax = max(self.special_cost(t.c) for t in self.plans)
        self.exc = max(max(self.a+z.c, (self.a+z.c)/2+z.J,
                           (self.a+z.c)/2+z.L+z.z/2) for z in self.plans)

    def special_cost(self,c):
        B = (self.a+c)/2
        t = self.rate
        return max(B+t/2, 2*B+t-self.L, 3*B/4+t, 3*B/2+2*t-self.L, t)

    def static_tests(self):
        target = {'a':'.652336','w':'.264747','r':'1.6563','R':'2.052',
                  'doc':'.080','ex':'.109','rate':'.136','due':'.19','phi':'.50',
                  'active':'.075','portion':'.465','vmax':'1.30','floorv':'.1143'}
        for k,v in target.items():
            check(getattr(self,k) == F(v), 'p3 constant', k)
        check(self.tol == F(805306,T) and self.sigma == F(805336,T), 'C21 tolerance')
        check(self.sr == F('.54') and self.unit == self.doc and self.fee == 2*self.doc,
              'track parameters')
        a,u,xi,t,D,L = self.a,self.doc,self.ex,self.rate,self.due,self.L
        check(0 < 2*self.K < a < self.r-1 and F('.64') <= a <= F('.661')
              and self.K <= F('.24') and F('1.646') <= self.r < F('1.66')
              and 2 <= self.R <= F('2.1'), 'price scales')
        check(self.B1 == self.B2 == self.y1 == 0 and self.d == self.d1 and self.ext == self.o,
              'unused parameter guard')
        check(self.w > 0 and self.C >= max(2*self.o, 1-self.Q+self.K+u, self.K)
              and self.r*self.floorv >= u+xi and xi >= 0
              and u+xi <= 1-self.Q and a <= (self.R-1)*(1-u-xi), 'width and base prices')
        check(0 < self.b3 <= self.Q and self.d <= self.o <= min(self.b,1-self.Q)
              and self.beta >= 0 and 0 <= self.active <= min(self.t,self.d,u+xi)
              and self.t <= self.o and 0 <= self.portion <= 1 and self.tol <= F(4,10**9),
              'budget constraints')
        check(0 < u <= t <= D <= self.d-xi and D <= L <= self.phi <= a
              and self.phi >= HALF and 2*D <= 1 and 2*a+2*self.K <= 3, 'track fees')
        check(min(3*self.phi, 2*self.phi+L) >= 2*a+u and 2*L >= a+u
              and 4*L >= 2*a+2*t, 'tracks (9)')
        check(self.sr <= min(a,self.gmax) and self.gmax <= a+self.K
              and a+self.gmax-self.sr >= max(a,self.gmax), 'tracks (10) overall')
        check(1+F('2.1')*self.vmax+5+self.exc < 10, 'exceptional payment')
        check(self.p0 == F(2000000,3569419) and self.k0 == F(1304672,3569419)
              and self.u0 == F(2264747,3569419) and 2*self.u0 == (2+self.w)*self.p0,
              'p/k/u')
        check(HALF < self.p0 < 1 and 0 <= self.sigma <= F(4,10**9), 'clock scales')
        check(self.start == 1 and self.sat == 3
              and self.p == tuple(map(F,('0','.22','.39','.475','1')))
              and len(self.p)==len(self.A) and self.A[0]==0
              and list(self.A)==sorted(self.A) and self.A[self.sat]==self.A[-1]==self.Q,
              'posterior grid')
        check(set(self.menu) == set('noc'), 'menu families')
        for kind,rows in self.menu.items():
            check((0,u+xi)+(0,)*12 in rows, 'default absent plan', kind)
            for j,z in enumerate(rows):
                B = (a+z.c)/2
                check(-a/2 <= z.c <= self.K and B >= u
                      and self.active <= z.x+z.y <= self.o
                      and min(z.x,z.y,z.z,z.u,z.ell,z.bias,z.rho,z.L,z.J) >= 0
                      and z.tail() >= 4*z.bias and max(z.L,z.J) <= F(1,3),
                      'plan lengths',kind,j)
                check(0 <= z.D <= 3 and z.x+z.D/2 >= z.c and z.x+z.D >= z.c
                      and z.D >= (z.z+z.u+z.ell)/2 + z.rhoPlus
                      and z.z <= min(F('.21'),self.r*self.floorv)
                      and self.C-2*self.o >= z.z/2, 'plan reserve',kind,j)
                check(z.rho <= min(z.ell/6,z.z/2) and z.rho <= z.rhoPlus <= min(z.ell/3,z.z/2)
                      and abs(z.d1) <= B/6 and 0 <= z.d2 <= B/6
                      and 2*z.x+z.tail()+z.u+4*z.ell/3 <= 2*self.o, 'pure booking quota',kind,j)
                if kind!='c':
                    check(not any((z.z,z.L,z.J,z.bias,z.ell,z.d1,z.d2,z.rho,z.rhoPlus)),
                          'upgrade outside c',kind,j)
                if kind=='n':
                    check(z.c >= 0 and z.y == 0, 'ordinary plan',j)
                g = self.special_cost(z.c)
                for b in (0,1):
                    check(min(g+L,2*g)+b*B/2 >= 2*B+(1+b)*t, 'mixed S track',kind,j,b)
        return {'menus':{k:len(v) for k,v in self.menu.items()},
                'gmax':ratio(self.gmax),'exception':ratio(self.exc),
                'exception_slack_at_2.1':ratio(4-F('2.1')*self.vmax-self.exc),
                'sponsorship_slack':ratio(self.r*self.floorv-u-xi),
                'sigma':ratio(self.sigma),'unit':T}

    def clock(self,data,source_bounds=None):
        tokens = data.split()
        check(len(tokens)==5,'clock record')
        n,m,N,i = map(int,tokens[:4])
        mu = F(tokens[-1])
        check(0<n<m<N and 0<=i<=n and 0<mu<1 and N*H<1, 'clock ranges')
        y,b,z,v = [clock_power(j) if source_bounds is None else source_bounds[j] for j in (n,m,N,i)]
        check(0 < z.lo <= z.hi < b.lo <= b.hi < y.lo <= y.hi < v.lo <= v.hi <= 1,
              'clock power order')
        k,l,e0 = 1-z, y-z, n*H-1+y
        S = (y*y-b*b)/(2-H)
        R1 = (b*b-z*z)/(2-H)
        U = (1-(1+i*H)*v)/(1-(1-H)*v)
        F0,ev = y-b-S/v,l-S/v-R1
        e = ev + U*S/v
        check(0<=U.lo<=U.hi<=1 and F0.lo>0 and ev.lo>0 and 0 < e.lo < e.hi < l.lo,
              'clock derived domains')
        fees = (self.doc,2*self.doc,2*self.rate,2*self.rate,min(3*self.rate,2*self.due))
        check(fees==tuple(map(F,('.08','.16','.272','.272','.38'))), 'track vector order')
        charges = (l-e-(N-m)*H*z/(1-H),l-2*e,l-2*e+e0/2,
                   l-2*e+e0-z*(b-z)/(1-H),l-2*e+e0)
        eps,delta,win = F(1,10**24),F(1,10**10),10**13
        raw = 30000*eps+100*eps/delta+self.a*delta+15*win*eps+F(3,win)
        total_error = raw+120*self.sigma
        check(total_error < NU,'node error budget')
        zeta = self.p0*self.r*(self.R*self.vmax**2+(1+self.vmax)/2)/10**8
        total = k+20*N*H**2+2*mu*self.u0+mu*(NU+zeta)
        slack = {'e0':e0,'e0-F0':e0-F0,'ev-e0':ev-e0,'y-b-e0':y-b-e0,
                 'P':mu*self.u0-z-e,'G':mu*self.k0-k+2*e,
                 **{key:mu*self.p0*c/2-bb for key,c,bb in zip(
                     ['X','E_prot','E_hat','H2','H3'],fees,charges)},
                 'r-nu-total':self.r-NU-total}
        for key,r in slack.items():
            check(r.lo>0,'strict clock slack',key,r.bounds())
        depth = math.ceil((2-self.r)*(1+self.p0*10**8)/NU)
        check(depth == 19258036455460, 'recursion depth')
        check((n,m,N,i,mu)==(35895308,47137963,62152656,8348674,F('.940454003')),
              'clock identity')
        check(source_bounds is not None or total.bounds(36) == ['1.656287368998136438900735230245816749',
                                   '1.656287368998136438900735230245816750'], 'clock bracket')
        return {'powers':{name:t.bounds(48) for name,t in zip('ybzv',(y,b,z,v))},
                'derived':{name:t.bounds() for name,t in zip(
                    ['k','l','e0','S','R1','U_i','F0','e_v','e'],(k,l,e0,S,R1,U,F0,ev,e))},
                'fees':tostr(fees),'charges':[bb.bounds() for bb in charges],
                'p0_k0_u0_mu':tostr((self.p0,self.k0,self.u0,mu)),
                'epsilon_cost':ratio(raw),'total_error':ratio(total_error),
                '120_sigma':ratio(120*self.sigma),'zeta':ratio(zeta),
                'positive_slacks':{key:r.bounds() for key,r in slack.items()},
                'total':total.bounds(), 'ceiling_15':decimal(total.hi,15,True),
                'depth_multiple':depth}

# Geometry is checked constructively. A split replaces one vs the other endpoint
# by exactly the same binary midpoint, leaving the other vertices fixed.
class Leaf(NamedTuple):
    group: int
    birth: int
    route: tuple
    corners: tuple
    zero: int
    data: list


def priority(j):
    return j in {1,4,5}


def capped(j):
    return j in {3,5}


def seeds(c):
    for h,lr in enumerate([(ZERO,c.r),(ZERO,c.r),(c.r,c.R),(c.R,c.R),(c.r,c.R),(c.R,c.R)]):
        lo,hi = lr
        if h in (0,2):
            yield h,((lo,ONE),(hi,ONE))
        elif h==3:
            yield h,((hi,ONE),)
        else:
            for l,r in [(ZERO,HALF),(HALF,ONE)]:
                if h==5:
                    yield h,((hi,l),(hi,r))
                else:
                    yield h,((lo,l),(hi,l),(hi,r))
                    yield h,((lo,l),(lo,r),(hi,r))


def content(points):
    if len(points)==1:
        return ONE
    (x,y),(u,v) = points[:2]
    if len(points)==2:
        return max(abs(u-x),abs(v-y))
    w,t = points[2]
    return abs((u-x)*(t-y)-(v-y)*(w-x))/2


def forest(c,records):
    starts = list(seeds(c))
    check(len(starts)==13,'price seeds')
    stack = [(j,root,(),xs) for root,(j,xs) in enumerate(starts)][::-1]
    mass = [ZERO]*6
    for line in records:
        check(stack,'trailing record')
        j,root,route,pts = stack.pop()
        if type(line) is int:
            left,right = divmod(line,4)
            check(0 <= left < right < len(pts), 'invalid edge split',line)
            mid = tuple((x+y)/2 for x,y in zip(pts[left],pts[right]))
            check(all((q*T).denominator==1 for q in mid),'midpoint off grid')
            for k in (right,left):
                child = pts[:k]+(mid,)+pts[k+1:]
                check(0 < 2*content(child) == content(pts),'bad volume')
                stack.append((j,root,route+((line,k),),child))
        else:
            zero, payload = line
            check(integer(zero) in (0,1) and len(pts)==len(payload),'leaf size')
            check(len(set(pts))==len(pts) and content(pts)>0,'degenerate price region')
            check(not (min(f for s,f in pts)<HALF<max(f for s,f in pts)), 'f crosses half')
            mass[j] += content(pts)
            yield Leaf(j,root,route,pts,zero,payload)
    check(not stack, 'truncated forest',len(stack))
    check(mass==[c.r,c.r,c.R-c.r,ONE,c.R-c.r,ONE],'price domain volume',mass)


def read_records(path):
    with (io.TextIOWrapper(path,encoding='ascii') if isinstance(path,io.BytesIO)
          else path.open('rt',encoding='ascii')) as stream:
        for line in stream:
            yield json.loads(line)


def posterior(c):
    # 16 triangles, all of their 3 vertices and 3 unordered edges, including
    # diagonals. Duplicate checks on common faces can be shared.
    pairs = set()
    volume = ZERO
    triangles = []
    for i,j in itertools.product(range(len(c.p)-1),repeat=2):
        square = [(i,j),(i,j+1),(i+1,j+1),(i+1,j)]
        for third in (1,3):
            tri = [square[k] for k in (0,third,2)]
            if any(x>y for x,y in tri):
                continue
            vertices = [(c.p[x],c.p[y]) for x,y in tri]
            volume += content(vertices)
            triangles.append(tri)
            for x,y in itertools.product(tri,repeat=2):
                pairs.add(tuple(sorted((x,y))))
    check(volume==HALF and len(triangles)==16 and len(pairs)==45, 'posterior coverage')
    return tuple(sorted(pairs))


class Role(NamedTuple):
    absent: bool
    signal: int
    p: int
    q: int

    def eligible(self,kind):
        return not self.absent and (kind in {0,1} or (kind==2 and self.signal>=1))

    def sends(self):
        return not self.absent and self.signal==2


def role(c,absent,x,y):
    i,j = min(c.sat,x),min(c.sat,y)
    level = int(x>=c.start)+int(y>=c.start)
    check(c.A[x]==c.A[i] and c.A[y]==c.A[j] and
          (i>=c.start)==(x>=c.start) and (j>=c.start)==(y>=c.start), 'improper saturation')
    return Role(absent,level,i,j)


def roles(c):
    return tuple(sorted({role(c,absent,i,j) for i,j in itertools.combinations_with_replacement(
        range(len(c.p)),2) for absent in (False,True)}))


class Answer(NamedTuple):
    raw: tuple
    plans: tuple
    schedules: tuple


def decode(c,kind,key,encoded):
    vector,mixtures = encoded
    vec = tuple(map(tick,vector))
    v,reserve,K,E,U = vec[:5]
    check(0 <= reserve <= v <= c.vmax and (kind==1 or reserve==0), 'reserve domain')
    if key.eligible(kind):
        check(v>=c.floorv,'exact eligibility')
    if capped(kind):
        check(v==0,'cap reply')
    check(max(map(abs,[K,E,U])) <= 5,'commitment domain')
    families = '' if key.absent else 'n' if not priority(kind) else (
               'co' if key.sends() and kind==1 else 'oo')
    check(len(mixtures)==len(families),'plan family')
    plans = []
    for table,terms in zip(families,mixtures):
        check(1<=len(terms)<=19,'plan support')
        weights = []
        for index,num in terms:
            check(0 <= integer(index) < len(c.menu[table]) and 0<integer(num)<=T,'plan term')
            weights.append((tick(num),c.menu[table][index]))
        check(sum(w for w,_ in weights)==1,'mass of plan')
        # Mix all 14 coordinates, not the five rounded projection entries.
        avg = Plan(*(sum(w*row[k] for w,row in weights) for k in range(14)))
        pos = sum(w*max(row.c,ZERO) for w,row in weights)
        check(pos >= max(avg.c,ZERO) and avg.tail()>=4*avg.bias and
              avg.x+avg.y >= c.active and avg.D >= (avg.z+avg.u+avg.ell)/2+avg.rhoPlus,
              'exact plan perspective')
        plans.append((avg,pos))
    schedule = []
    if kind==1 and not key.absent:
        # Joint selection of two times on a price cell. The four branch-specific
        # coefficients only minorize already fixed payments.
        seq = iter(vec[5:])
        grant = c.A[key.p]
        for side in (0,1):
            Amax,Gmax,Umax = ((c.active, c.beta+c.t-c.active,ZERO) if side==0 else
                              (c.t,c.beta,c.o-c.t))
            for h in ([0,1,2] if grant else [0]):
                for g in (0,1):
                    alpha = next(seq) if h==2 else ZERO
                    G,A = next(seq),next(seq)
                    U0 = next(seq) if side else ZERO
                    check(0<=G<=Gmax and 0<=A<=Amax and 0<=U0<=Umax and 0<=alpha<=grant,
                          'early schedule',side,h,g)
                    schedule.append((side,h,g,alpha,G,A,U0))
        check(next(seq,None) is None,'extra early coefficients')
    else:
        check(len(vec)==5,'nonflexible profile')
    return Answer(vec,tuple(plans),tuple(schedule))


def early(c,s,f,key,ans):
    v,_,_,D,_ = ans.raw[:5]
    grant = ZERO if key.absent else c.A[key.p]
    hit = c.A[key.q]
    base = ((c.r-s)*v-hit, c.w-s*v, c.w-s*v+2*(c.o-c.t), c.w+c.C-s*v)
    if not ans.schedules:
        for k,p in enumerate((min(1,s),min(2,s),min(1,s),ZERO)):
            yield 'early'+str(k),base[k]+grant*p-D
        return
    Gvectors = ((s-f-1,s-f,s-f,s-f),(ZERO,2,2,ZERO))
    Avec = (-1-f,1-f,1-f,-f)
    Uvec = (-1-f,1-f,-1-f,-1-f)
    replacement = s-c.R*f
    for _,h,g,alpha,G,A,U in ans.schedules:
        if h==0:
            extra = (grant*s,)*4
        elif h==1:
            extra = (grant,2*grant,2*grant,ZERO)
        else:
            extra = tuple((grant-alpha)*z+alpha*replacement for z in (1,2,1,0))
        for k in range(4):
            yield 'early'+str(k), (base[k]+extra[k]+G*Gvectors[g][k]+A*Avec[k]+U*Uvec[k]-D)


@lru_cache(maxsize=640)
def outer_constants(c,min_s,protected,quantized=False):
    # Two directions, exact affine supports. Outside s_min no price is
    # lowered. A2 and E2 are the costs for the nonsingleton contribution.
    constants = []
    lo,hi = (down,up) if quantized else (exact,exact)
    for z in c.menu['o']+c.menu['c']:
        B = (c.a+z.c)/2
        C = hi(2*B/3)
        side = min_s*z.z/4
        single = min(z.z/2,lo(z.ell/6)+lo(side))
        psi = min(z.rhoPlus,lo(z.ell/6)+lo(c.portion*side))
        check(min(single,psi)>=z.rho, 'structural income')
        a1 = [hi(B/2),C-lo(z.ell/6)-lo((2-c.portion)*side)+z.rho,
              C-z.d1-lo(z.ell/6)-lo(side)+z.rho,C+2*z.d2-lo(z.ell/6)-z.z+z.rho]
        a2 = [C-z.d1,C+2*z.d2]
        if not protected:
            a1 += [C+2*z.d1-z.z/2+z.rho,C-z.d2-z.z/2+z.rho]
            a2 += [C+2*z.d1]
        base1,base2 = max(a1),max(a2)
        b2 = max(base2,B-z.J-z.bias)
        b1 = max(base1,B-z.J-z.bias-single+z.rho)
        e1,e2 = ((base1,base2) if protected else
                 (max(base1,B-z.L-z.z+z.rho),max(base2,B-z.L-z.z/2)))
        check(base1<=base2 and b1<=b2 and e1<=e2,'ordered outsider charges')
        constants.append((z,B,psi,b1,b2,e1,e2))
    return tuple(constants)


@lru_cache(maxsize=2200)
def other_pure(c,kind,s,f,min_s,protected,check_coincident=True,quantized=False):
    # For each of the five q breakpoints use the worst actual menu endpoint,
    # including both the inner and outer cases. The two ordinary endpoints
    # additionally protect non-retained participants at 2a/3.
    lo,hi = (down,up) if quantized else (exact,exact)
    rows = []
    for j in [1,2]:
        ordinary = max(hi(c.a/2)+hi(f*z.c/2)+(s-j)*z.x for z in c.menu['n'])
        rows.append((F(j-1),max(ordinary,hi(c.L)+(s-j)*c.d)))
    for iq,q in enumerate([ZERO,HALF,f,(1+f)/2,ONE]):
        m = min(q,f)
        b = min(2*q-1,f)
        Z = max(ZERO,2*q-1-f)/2
        debts = []
        for z,B,psi,b1,b2,e1,e2 in outer_constants(c,min_s,protected,quantized):
            shared = (s-1-q)*z.x+s*(z.y-z.z)-z.tail()*(HALF+Z)-(z.u+z.ell)*(1+q)/2
            inner = hi(f*B)
            if kind==3:
                outer = hi(B+z.L+q*(z.z/2-z.rho))
                if iq==4 or (q==1 and check_coincident):
                    outer = max(outer,hi(B+z.J-z.rho))
            else:
                extra = [hi((f-m)*b1+m*b2)+z.bias*b,hi((f-m)*e1+m*e2)]
                if iq==4 or (q==1 and check_coincident):
                    extra.append(hi(f*(B+z.J)))
                outer = max(extra) - z.rho - lo(max(ZERO,q-f)*(psi-z.rho))
            debts.append(hi(shared)+max(inner,s*z.z+outer))
        rows.append((q,max(debts)))
    return tuple(rows)


def own(c,s,f,key,ans,round_means):
    v,_,K,_,_ = ans.raw[:5]
    H1 = s-1+(c.r-s)*v-K
    H2 = c.w+s*(1-v)-K
    for j,(z,positive_c) in enumerate(ans.plans):
        values = (z.c,positive_c,z.x,z.y,z.D)
        if round_means:
            values = tuple(F(math.floor(x*T),T) for x in values)
        correction,_,idle,used,debit = values
        yield 'receipt',c.r*v-debit
        if j==0:
            if key.signal>=1:
                yield 'notified',c.r*v+idle-correction-c.doc-c.ex
            yield 'last_single',H1-(c.a-f*correction+(s-1)*idle)
        yield 'last_other',H2-(c.a-f*correction+(s-2)*idle-used)


@lru_cache(maxsize=800)
def peak_charges(c,s,is_priority,quantized=False):
    hi = up if quantized else exact
    # Single-payee rule and the two marked endpoints.
    slot = []
    for share in (ZERO,HALF,ONE):
        slot.append(max((z.c if share else max(z.c,ZERO))+(s-1)*z.x+
                        (ZERO if is_priority else s*z.y)-share*z.D for z in c.plans))
    def stars(wide):
        for z in c.plans:
            charge = hi(c.special_cost(z.c))+max(ZERO,(s-1)*z.x+s*z.y)
            yield charge if wide else charge-min((z.y-z.z+z.u+z.ell)/4,z.D/2)
    return tuple(slot),max(stars(False)),max(stars(True))


@lru_cache(maxsize=2000)
def mixed_baselines(c,kind,s,f,B,quantized=False):
    hi = up if quantized else exact
    slot,narrow,broad = peak_charges(c,s,priority(kind),quantized)
    bounds = []
    for wide in [False,True]:
        choices = []
        for m,j,e in itertools.product(range(3),range(3),range(2)):
            if j>m or m+e>2:
                continue
            free = 2-j-e
            full = bool(e or m==2 or (m==1 and priority(kind)))
            if wide or j==0:
                per,peak = c.K,slot[0]
            elif j==1 and e==0:  # m=1 or m=2, missing B can transmit eligibility
                per,peak = -(c.doc+c.ex) if B else ZERO,slot[2]
            else:
                per,peak = ZERO,slot[1]
            signed = j*per
            # Irregular. An unretained participant's d is subtracted once;
            # account the loss of one track instead of claiming a nonexistent b3.
            debt = (c.doc if j else ZERO) + (2*f*c.K if wide and j==2 else signed)
            choices.append(debt+free*c.due-c.b3*s-free*c.d)
            if not full:
                check(free>0, 'second track alternatives')
                choices.append(debt+(free-1)*c.due-free*c.d)
            # Regular. The reserve for a person who bears the peak is replaced
            # completely. If S bears it, maximize its charge and loss jointly.
            base = hi(c.gmax) if e else (c.a if m==2 else c.phi)
            adjust = [base+signed]
            if e:
                adjust.append((broad if wide else narrow)+signed)
            if j:
                adjust.append(base+(j-1)*per+peak)
            if free:
                adjust.append(base+signed+s*c.d)
            choices.append(max(adjust)-s*(c.b+(c.b3 if full else ZERO))-free*c.d)
        bounds.append(max(choices))
    known3 = [c.K+c.doc]
    for m in range(4):
        known3.append(hi(m*c.K/3)+c.a+(hi(c.gmax)-c.sr if m<3 else ZERO)-(c.b-c.o)*s)
    return *bounds,max(known3)


def mixed(c,kind,s,f,key,ans,zero,quantized=False):
    hi = up if quantized else exact
    v,reserve,K,_,N = ans.raw[:5]
    k2,kw,k3 = mixed_baselines(c,kind,s,f,key.signal==2,quantized)
    x = c.w-s*v+c.r*((v-reserve)/3+(1-f)*reserve)
    wide = c.w+c.C-s*v-c.r*f*reserve
    unknown = ZERO if (zero or not priority(kind)) else (1-c.ext)*(s-c.R*f)
    yield 'known_2',x-K-k2
    yield 'known_2wide',wide-K-kw
    yield 'unknown_2',x-N+1-c.A[key.q]+(c.ex if key.sends() else -c.doc)
    yield 'unknown_2wide_0',wide-N+1-c.Q
    yield 'unknown_2wide_1',wide-N+1-c.Q-c.doc-f*c.K+unknown
    yield 'unknown_2wide_2',wide-N+unknown-(ZERO if key.sends() else c.doc+f*c.K)
    tri = c.w+c.C-s*v+c.r*v/3
    yield 'known_3',tri-K-k3
    yield 'unknown_3',tri-N+1-c.Q-c.doc-hi(2*c.K/3)
    for width,count in [(4,3),(4,4),(5,5)]:
        gross = c.w+(width-2)*c.C-s*v
        yield 'known_'+str(width)+str(count), (gross-K-count*c.K+
                (c.r*v/3 if (width,count)==(4,4) else ZERO)-max(c.doc,c.a-(c.b-c.o)*s))
        yield 'unknown_'+str(width)+str(count),gross-N-(count-1)*c.K-c.doc

def payment(c,leaf,key,price,ans,quantized=False):
    s,f = price
    yield from early(c,s,f,key,ans)
    if not key.absent:
        v,_,K = ans.raw[:3]
        H1 = s-1+(c.r-s)*v-K
        H2 = c.w+s*(1-v)-K
        for j,(q,cost) in enumerate(other_pure(c,leaf.group,s,f,
                min(s0 for s0,_ in leaf.corners),key.eligible(leaf.group),True,quantized)):
            yield 'ordinary' if j<2 else 'priority',H1+q*(H2-H1)-cost
    yield from mixed(c,leaf.group,s,f,key,ans,leaf.zero,quantized)


class Metrics:
    def __init__(self,c):
        self.c = c
        self.low = {}
        self.n = Counter()
        self.negative = Counter()
        self.arg = {}

    def add(self,k,x,where,multiplicity=1):
        self.n[k] += multiplicity
        if x<0:
            self.negative[k] += multiplicity
        if k not in self.low or self.low[k] > x:
            self.low[k] = x
            self.arg[k] = where
        # Exact values pass even the narrower tol, leaving 30 ticks unspent.
        check(x >= -self.c.tol,'insufficient payment',k,where,x)

    def report(self):
        name = min(self.low,key=self.low.get)
        return {'checks':sum(self.n.values()),'negative':sum(self.negative.values()),
                'worst':name, 'minimum':ratio(self.low[name]),
                'ticks_at_minimum':ratio(T*self.low[name]),'location':tostr(self.arg[name]),
                'by_family':{k:{'n':self.n[k],'negative':self.negative[k],
                                'minimum':ratio(v),'at':tostr(self.arg[k])} for k,v in self.low.items()}}


def symmetric(iterator,reverse):
    for index,((a,x),(b,y)) in enumerate(zip(iterator,reverse,strict=True)):
        check(a==b,'different tests on reverse polarization')
        yield index,a,(x+y)/2


def weighted(c,point,answer):
    x,y = point
    p,q = c.p[x],c.p[y]
    K,D,N = answer.raw[2:5]
    return p*K+(1-q)*D+(q-p)*N


def threshold_test(c):
    # Check transmission on the complete collection of ordered endpoint pairs.
    # Saturation may only change the lookup key, not the signal or the offer.
    n=0
    points=list(itertools.combinations_with_replacement(range(len(c.p)),2))
    for (i,j),(k,l) in itertools.product(points,repeat=2):
        if c.p[i]>c.p[l]:
            continue
        for a,b in itertools.product((False,True),repeat=2):
            x=role(c,a,i,j)
            y=role(c,b,k,l)
            check((x.signal==2)==(i>=1) and (y.signal>=1)==(l>=1) and
                  (x.signal!=2 or y.signal>=1), 'signal implication')
            check((ZERO if a else c.A[x.p])<=c.A[y.q] and (not a or not x.sends()),
                  'grant implication')
            n+=1
    return n


def verify_all(c,leaves):
    keys = roles(c)
    check(len(keys)==20,'alphabet')
    edges = posterior(c)
    stats = Counter()
    counts = Counter()
    flags = Counter()
    signals = Counter()
    agenda = Counter()
    exact = Metrics(c)
    floor_own = Metrics(c)
    grid_result = Metrics(c)
    lean_result = Metrics(c)
    stats["ordered_arc_checks"]=threshold_test(c)
    gap = ZERO
    structural_gap = ZERO
    for seq,leaf in enumerate(leaves):
        h = leaf.group
        counts[h]+=1
        flags[(h,leaf.zero)]+=1
        stats['max_depth']=max(stats['max_depth'],len(leaf.route))
        bank = []
        copies = [1]*len(leaf.corners)
        copies[-1] += 3-len(copies)
        for j,sheet in enumerate(leaf.data):
            answers = {}
            # At these dyadic coordinates the only first-scale product
            # roundings (r/3,r*f,r*(1-f),R*f) are identities.
            _, f0 = leaf.corners[j]
            check(all((u*T).denominator==1 for u in
                      (c.r/3,c.r*f0,c.r*(1-f0),c.R*f0)), 'first-grid products')
            for key,encoded in zip(keys,sheet,strict=True):
                ans = decode(c,h,key,encoded)
                answers[key] = ans
                stats['actions']+=1
                signals[(h,int(key.absent),key.signal)]+=1
                if capped(h):
                    stats['capped']+=1
                if key.eligible(h):
                    stats['eligible']+=1
                    stats['eligible_binding']+=int(ans.raw[0]==c.floorv)
                stats['v_bounds']+=1
                if key.absent and ans.raw[1]:
                    stats['absent_reserve_positive']+=1
                if key.absent and key.signal==2:
                    stats['absent_B']+=1
                stats['schedules']+=len(ans.schedules)
                stats['mixtures']+=len(ans.plans)
                for block in encoded[1]:
                    stats['max_support']=max(stats['max_support'],len(block))
                    stats['terms']+=len(block)
                if ans.plans:
                    agenda[(h,'co' if key.sends() and h==1 else
                            'oo' if priority(h) else 'n')]+=1
            bank.append(answers)
            # Role polarizations use the original indices including p,q beyond
            # the plateau, never replacing these weights with saturated ones.
            for x,y in edges:
                for absent in (False,True):
                    a = answers[role(c,absent,*x)]
                    b = answers[role(c,absent,*y)]
                    val = (weighted(c,x,b)+weighted(c,y,a))/2
                    exact.add('posterior',val,(seq,h,j,absent,x,y))
                    grid_result.add('posterior',val,(seq,h,j,absent,x,y))
                    lean_result.add('posterior',val,(seq,h,j,absent,x,y),copies[j])
            stats['corners']+=1
        for x,y in itertools.combinations_with_replacement(range(len(bank)),2):
            for rk,key in enumerate(keys):
                place = (seq,h,x,y,rk)
                stats['crosses']+=1
                repeat = copies[x]*copies[y] if x!=y else copies[x]*(copies[x]+1)//2
                stats['lean_crosses']+=repeat
                a,b = bank[y][key],bank[x][key]
                s,f = leaf.corners[x]
                t,g = leaf.corners[y]
                # v>=reserve was checked exactly in decode. No slack for this.
                check((a.raw[0]-a.raw[1])+(b.raw[0]-b.raw[1])>=0,'perspective reserve')
                one = symmetric(payment(c,leaf,key,(s,f),a),
                                payment(c,leaf,key,(t,g),b))
                two = symmetric(payment(c,leaf,key,(s,f),a,True),
                                payment(c,leaf,key,(t,g),b,True))
                for (index,k,val),(ind2,k2,val2) in zip(one,two,strict=True):
                    check(index==ind2 and k==k2 and val2<=val,'structural rounding direction')
                    structural_gap = max(structural_gap,val-val2)
                    exact.add(k,val,place+(index,))
                    grid_result.add(k,val2,place+(index,))
                    # Market / Critical are conservative upper bounds. The
                    # other charges and own responses use exact ratios in Lean.
                    lval=val2 if k in ('ordinary','priority','known_2','known_2wide') else val
                    lean_result.add(k,lval,place+(index,),repeat)
                precise = symmetric(own(c,s,f,key,a,False),own(c,t,g,key,b,False))
                rounded = symmetric(own(c,s,f,key,a,True),own(c,t,g,key,b,True))
                for (ix,k,val),(iy,k2,val2) in zip(precise,rounded,strict=True):
                    check(ix==iy and k==k2,'projection test order')
                    exact.add(k,val,place+(ix,))
                    floor_own.add(k,val2,place+(ix,))
                    grid_result.add(k,val2,place+(ix,))
                    lean_result.add(k,val,place+(ix,),repeat)
                    gap = max(gap,abs(val-val2))
    check([counts[h] for h in range(6)]==[30,205,1,1,4,2], 'p3 leaf histogram')
    check(stats['crosses']==27080 and stats['eligible']==6768 and stats['capped']>0,
          'expected p3 coverage',stats)
    check(stats['lean_crosses']==243*6*20 and lean_result.n['posterior']==243*3*90,
          'padded Lean test count')
    check(gap < F(10,T),'mean projection error')
    check(exact.n==grid_result.n and structural_gap < F(10,T*T), 'structural quantization')
    check(min(exact.low.values())-F(30,T)>-c.tol, '30-tick robustness')
    return {'leaves':sum(counts.values()),'domain_leaves':dict(counts),
            'leaf_flags':{str(k):v for k,v in flags.items()},
            'actions_by_domain_absent_level':{str(k):v for k,v in signals.items()},
            'menus_used':{str(k):v for k,v in agenda.items()},'counts':dict(stats),
            'exact':exact.report(),'floor_own_only':floor_own.report(),'grid':grid_result.report(),
            'lean_padded':lean_result.report(),
            'max_abs_change_structural_T2':ratio(structural_gap*T*T),
            'max_abs_change_own_ticks':ratio(gap*T),
            'paid_checks_excluding_reserve':sum(exact.n.values()),
            'paid_plus_exact_reserve':sum(exact.n.values())+stats['crosses']}


def adverse(c,leaves,clock,price):
    # Corrupt the actual first action of a p3 leaf, not a contrived price.
    tested = {}
    def must_reject(name,op):
        try:
            op()
        except Reject as exc:
            tested[name]=str(exc)
            return
        raise Reject(('accepted damaged certificate',name))
    key = roles(c)[0]
    v,mix = leaves[0].data[0][0]
    check(leaves[0].group==0 and tick(v[0])==c.floorv,'exact control seed')
    damaged = price.read_bytes().replace(str(v[0]).encode(),str(v[0]-1).encode(),1)
    def damaged_certificate():
        # Fully re-encode the single-tick corruption, read through the same
        # streams, and call the same pricing verifier used on the original.
        stream = io.BytesIO(damaged)
        corrupted = list(forest(c,read_records(stream)))
        verify_all(c,corrupted)
    must_reject('v_one_tick_too_low',damaged_certificate)
    check('exact eligibility' in tested['v_one_tick_too_low'], 'wrong reason for bad eligibility')
    cap = next(leaf for leaf in leaves if leaf.group==3)
    v,mix = cap.data[0][0]
    must_reject('v_one_tick_above_zero_cap',lambda:decode(c,3,key,([1]+v[1:],mix)))
    err = [[list(t) for t in block] for block in mix]
    err[0][0][1] -= 1
    must_reject('missing_weight_tick',lambda:decode(c,3,key,(v,err)))
    def missing_last():
        records=list(read_records(price))
        list(forest(c,records[:-1]))
    must_reject('missing_leaf',missing_last)
    bad_clock = clock.split()
    bad_clock[-1] = '9/10'
    must_reject('wrong_clock_mu',lambda:c.clock(' '.join(bad_clock)))
    key = role(c,False,4,4)
    v,mix = cap.data[0][roles(c).index(key)]
    bad_entry = [*v]
    bad_entry[2]=T*-5
    alt = decode(c,3,key,(bad_entry,mix))
    must_reject('insufficient_committed_cash',lambda:Metrics(c).add(
        'posterior',weighted(c,(4,4),alt),'damaged K'))
    return tested


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--source',type=Path,default=C21)
    parser.add_argument('--out',type=Path,required=True)
    args = parser.parse_args()
    files = args.source/'checks'
    params = files/'parameters.json'
    price = files/'records.tsv'
    clock = files/'clock.txt'
    c = Contract(json.loads(params.read_text(),object_pairs_hook=nodup))
    result = {'hashes':{x.name:digest(x) for x in (params,price,clock,Path(__file__))},
              'static':c.static_tests(),'clock':c.clock(clock.read_text())}
    print('STATIC / CLOCK PASS',result['clock']['total'],flush=True)
    leaves = list(forest(c,read_records(price)))
    result['negative_controls'] = adverse(c,leaves,clock.read_text(),price)
    print('DAMAGED CONTROLS REJECTED',list(result['negative_controls']),flush=True)
    result['price'] = verify_all(c,leaves)
    args.out.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print('FULL PRICE PASS',result['price']['counts'])
    print('MONEY',result['price']['exact']['checks'],'INCLUDING RESERVE',
          result['price']['paid_plus_exact_reserve'])
    print('MINIMUM',result['price']['exact']['worst'],result['price']['exact']['minimum'])
    print('AUTHOR GRID',result['price']['grid']['minimum'])
    print('LEAN PADDED',result['price']['lean_padded']['checks'],result['price']['lean_padded']['minimum'])
    print('MEAN TRUNCATION CHANGE (TICKS)',result['price']['max_abs_change_own_ticks'])


if __name__=='__main__':
    main()
