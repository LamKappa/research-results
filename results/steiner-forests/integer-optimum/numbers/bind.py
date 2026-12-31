#!/usr/bin/env python3
"""Compare C21 source data to the actual Lean inputs, without running Lean.

The declaration payloads in Part, Root, Market, Critical and Menu are rebuilt from
the independent direct rational formulas. The checker compares lexical tokens,
including exact numerator and denominator in each bound and all branch indices.
"""
import argparse
import ast
from collections import Counter
from fractions import Fraction as F
import itertools
import json
from pathlib import Path
import re
import runpy
from types import SimpleNamespace

R = SimpleNamespace(**runpy.run_path(str(Path(__file__).with_name('replay.py'))))
T,check = R.T,R.check
KIND = ['ordinary','priority','high','capOrd','highPri','capPri']
DEFAULT = Path(__file__).resolve().parents[1]/'formal/RP/SF165'


def token_list(a):
    return re.findall(r'\w+|[^\s\w]',a)


def same(actual,expected,name):
    a,e = token_list(actual),token_list(expected)
    if a==e:
        return
    pos = next((i for i,(x,y) in enumerate(zip(a,e)) if x!=y),min(len(a),len(e)))
    raise R.Reject((name, 'first mismatching token',pos,'actual',a[max(pos-4,0):pos+8],
                    'expected',e[max(pos-4,0):pos+8]))


def within(text,start,stop):
    check(text.count(start)==1, 'missing or duplicate declaration',start)
    tail = text.split(start)[1]
    check(stop in tail, 'missing end anchor',stop)
    return tail.split(stop)[0]


def logical(x):
    return 'true' if x else 'false'


def grid(n):
    check(n==int(n),'nonintegral tick',n)
    n = int(n)
    return ('-' if n<0 else '')+('grid '+str(abs(n)) if n else '0')


def render(xs,l='⟨',r='⟩'):
    return l+','.join(xs)+r


def vec(xs):
    return render(xs,'[',']')


def grid_tuple(xs):
    return render(map(grid,xs))


def point(xs):
    return grid_tuple(t*T for t in xs)


def tri_points(pts):
    return ' '.join(map(point,expand(pts)))


def expand(xs):
    return list(xs)+[xs[-1]]*(3-len(xs))


def render_answer(c,kind,key,encoded):
    # Supplied entries are (v,reserve,K,D,N,...compressed early choices...)
    # and sparse 0-based menu indices. Restore every implicit zero length.
    answer = R.decode(c,kind,key,encoded)
    profiles = [grid_tuple(v*T for v in schedule[3:]) for schedule in answer.schedules]
    def mix(block):
        return vec(f'({j},{n})' for j,n in block)
    blocks = [mix(t) for t in encoded[1]]+['[]']*(2-len(encoded[1]))
    return render(list(map(grid,encoded[0][:5]))+[vec(profiles)]+blocks)


def menu_binding(c,path):
    body = within(path.read_text(),'def menu : Role → List Plan','end R65.Rate')
    expected = ''
    for k,name in zip('noc',('ordinary','anchored','upgrade')):
        expected += f' | .{name} => '+vec(grid_tuple(q*T for q in z) for z in c.menu[k])
    same(body,expected,'Menu')
    return sum(map(len,c.menu.values()))


def params_binding(c,source,data):
    n,m,N,i,mu=data.split()
    expected = {'scale':T,'tol':805306,'φ':c.phi,'σ':c.sigma,'β':c.beta,'b':c.b,'phys':F(1,2),
                'ε':F(1,10**24),'δ':F(1,10**10),'win':10**13,'μ':F(mu),'h':R.H,
                'n':int(n),'m':int(m),'N':int(N),'i':int(i),'ν':R.NU,
                'p':c.p0,'k':c.k0,'u':c.u0,
                'ζ':c.p0*c.r*(c.R*c.vmax**2+(1+c.vmax)/2)/10**8,'weight':F(mu)*c.p0,
                'depthMul':19258036455460}
    for k in 'r R a w K Q active b3 d doc due ex o floorv portion rate t vmax'.split():
        expected[k]=getattr(c,k)
    env={}
    def read(node):
        if isinstance(node,ast.Constant) and type(node.value) is int:
            return F(node.value)
        if isinstance(node,ast.Name):
            return env[node.id]
        check(isinstance(node,ast.BinOp),'unsupported parameter syntax')
        a,b=read(node.left),read(node.right)
        if isinstance(node.op,ast.Pow):
            check(0 <= b <= 60 and b==int(b),'exponent')
            return a**int(b)
        if isinstance(node.op,ast.Add):
            return a+b
        if isinstance(node.op,ast.Sub):
            return a-b
        if isinstance(node.op,ast.Mult):
            return a*b
        check(isinstance(node.op,ast.Div),'operator')
        return a/b
    for k,expr in re.findall(r'^def (\w+) : [ℚℕ] := (.+)$',source,re.M):
        check(k not in env,'duplicated parameter',k)
        env[k] = read(ast.parse(expr.replace('^','**'),mode='eval').body)
        check(env[k]==expected[k],'parameter mismatch',k,env[k],expected[k])
    check(set(env)==set(expected),'missing parameters',sorted(set(expected)-set(env)))
    return env


def axis_binding(c,rate):
    src=(rate/'Interface.lean').read_text()
    pairs=R.posterior(c)
    actual=within(src,'def postPairs : List (Coord × Coord) :=','def Votes')
    expected=vec(f'(({i},{j}),({k},{l}))' for (i,j),(k,l) in pairs)
    same(actual,expected,'all unsaturated posterior pairs')
    src0=within(src,'def coord (j : Index) : ℕ × ℕ :=','def index')
    keys=R.roles(c)
    same(src0,'match j.val with '+' '.join('| '+(str(j) if j<9 else '_')+
             f' => ({k.p},{k.q})' for j,k in enumerate(keys[:10])), 'coordinates')
    check(keys[:10]==tuple(k._replace(absent=False) for k in keys[10:]),'availability order')
    same(within(src,'def knot : ℕ → ℚ','def fee : ℕ → ℚ'),
         ' | 0 => 0 | 1 => 22/100 | 2 => 39/100 | 3 => 475/1000 | _ => 1','knots')
    same(within(src,'def fee : ℕ → ℚ','def bit (b : Bool)'),
         f' | 0 => 0 | 1 => {grid(c.A[1]*T)} | 2 => {grid(c.A[2]*T)} | _ => Q','offer')
    return len(pairs)


def powers(c,text,data,env):
    records={0:R.Enclosure(F(1),F(1))}
    step = (r'theorem pow(\d+) : Bound \(z (\d+)\) \((\d+/\d+)\) \((\d+/\d+)\) :='
            r'\s*Bound\.(oddStep|squareStep) \(k:=(\d+)\) pow(\d+) \(by decide \+kernel\)')
    for label,n,a,b,method,prev,prev_label in re.findall(step,text):
        key = int(n)
        odd = method=='oddStep'
        check(label==n and prev==prev_label and 2*int(prev)+int(odd)==key and key not in records,
              'power index',key)
        old=records[int(prev)]
        prod=old*old*((1-R.H) if odd else 1)
        box=R.Enclosure(F(a),F(b))
        check(0<box.lo<=prod.lo<=prod.hi<=box.hi<=1,'power bounds',key)
        # Independent series enclosure for every individual addition-chain node.
        z=R.clock_power(key)
        check(box.lo<=z.lo<=z.hi<=box.hi,'series outside Lean enclosure',key)
        records[key]=box
    check(len(records)==len(re.findall(r'^theorem pow\d+ :',text,re.M)), 'all power declarations')
    got = set()
    anchor = (r'theorem bound_(\w+) : Bound \(z Cfg\.(\w+)\) \((\d+/\d+)\) '
              r'\((\d+/\d+)\) := pow(\d+)')
    for k,src,a,b,n in re.findall(anchor,text):
        check(src==k and env[k]==int(n) and R.Enclosure(F(a),F(b))==records[int(n)],'power source',k)
        got.add(k)
    check(got==set('nmNi'),'clock exponents')
    computed=c.clock(data,source_bounds=records)
    return {'chain_nodes':len(records),'clock_bound':computed['total'],
            'remaining_slack':computed['positive_slacks']}


def batched(leaf,n,markets,critical):
    h=leaf.group
    min_price=min(s for s,f in leaf.corners)
    market=[markets.setdefault((R.priority(h),s,f),len(markets)) for s,f in leaf.corners]
    cut=[critical.setdefault((h,s,f,min_price),len(critical)) for s,f in leaf.corners]
    return expand(market),expand(cut),min_price


def part(c,leaf,n,path,markets,critical):
    text=path.read_text()
    keys=R.roles(c)
    h=leaf.group
    bank=[]
    for j,sheet in enumerate(leaf.data):
        bank.append(f'def table{n}_{j} : Bank := '+
                 vec(render_answer(c,h,k,x) for k,x in zip(keys,sheet,strict=True)))
    tables=expand([f'table{n}_{j}' for j in range(len(bank))])
    indices,cut,mn=batched(leaf,n,markets,critical)
    low=max(f for s,f in leaf.corners)<=R.HALF
    pts=tri_points(leaf.corners)
    kind=KIND[h]
    guard=' '.join(f'⟨market{i},critical{j}⟩' for i,j in zip(indices,cut))
    body=bank+[f'def cell{n} : Cell := ⟨{logical(low)},{logical(leaf.zero)},tri '+ ' '.join(tables)+'⟩',
               f'def patch{n} : Patch := (tri {pts})',f'def guard{n} : Three Limits := tri {guard}',
               f'theorem setup{n} : PatchOK .{kind} patch{n} cell{n}.low ∧ ∀ i, BankOK .{kind} (cell{n}.price i) := by decide +kernel']
    proofs=[f'setup{n}']
    for i,j in itertools.combinations_with_replacement(range(3),2):
        proofs.append(f'couple{n}_{i}{j}')
        body.append(f'theorem {proofs[-1]} : pairChecks .{kind} patch{n} guard{n} cell{n} ({i},{j}) = true := by decide +kernel')
    body.append(f'theorem tested{n} : Evidence .{kind} patch{n} guard{n} cell{n} := '+render(proofs))
    body.append(f'def part{n} : Checked .{kind} patch{n} :=')
    body.append(f'sealCell .{kind} cell{n} {pts} {logical(R.priority(h))} ({grid(mn*T)})')
    for nm,ids in [('market',indices),('critical',cut)]:
        body.append(' '.join(f'{nm}{i}' for i in ids))
    body.append(f'tested{n} (by decide +kernel) (by decide +kernel)')
    for nm,ids in [('marketOk',indices),('criticalOk',cut)]:
        body.append(' '.join(f'{nm}{i}' for i in ids))
    same(text[text.index('def table'):text.index('end R65.Rate.Tables')],
         '\n'.join(body),path.name)


def serialize(q):
    n=q.numerator
    return f'(frac {max(n,0)} {max(-n,0)} {q.denominator-1})'


def split(x,y):
    return f'(splitB {x} {y})'


def market_text(c,pr,s,f,n):
    norm=[max(R.up(c.L)+(s-j)*c.d,
               max(R.up(c.a/2)+R.up(f*z.c/2)+(s-j)*z.x for z in c.menu['n'])) for j in (1,2)]
    # wide major, B minor, both taken with their own bool rather than a
    # combined freedom to choose whether the plan is eligible.
    pair=[R.mixed_baselines(c, int(pr),s,f,flag,True) for flag in (False,True)]
    nrm=split(*map(serialize,norm))
    duo=split(*(split(*(serialize(q[j]) for q in pair)) for j in range(2)))
    return (f'def market{n} : Market := ⟨{nrm},{duo}⟩\n'
            f'theorem marketOk{n} : market{n}.OK {point((s,f))} {logical(pr)} := by decide +kernel')


def critical_text(c,h,s,f,mn,n):
    def values(secure,coincident):
        return [amount for _,amount in R.other_pure(c,h,s,f,mn,secure,coincident,True)[2:]]
    def five(secure):
        # Lean's named .one carries the extra q=1 test. Rechecking every
        # coincident endpoint in replay.py is weakly stronger.
        z=values(secure,True)
        return '(cut5 '+' '.join(map(serialize,z))+')'
    row=split(five(False),five(True)) if h==2 else ('fun _ => '+five(h in (0,1)))
    return (f'def critical{n} : Critical := {row}\n'
            f'theorem criticalOk{n} : CriticalOK .{KIND[h]} {point((s,f))} ({grid(mn*T)})'
            f' critical{n} := by decide +kernel')


def bounded_supports(c,markets,critical):
    # Compare every stored bound to its mathematical target including the
    # correct half-open branch at q=1, independently of the lexical binding.
    counts=Counter()
    max_change={}
    def enter(name,amount,ceiling):
        check(amount<=ceiling,'unsafe upper bound',name,amount,ceiling)
        counts[name]+=1
        counts[name+'_strict']+=int(amount<ceiling)
        max_change[name]=max(max_change.get(name,0),ceiling-amount)
    for pr,s,f in markets:
        for j in (1,2):
            def ordinary(hi):
                return max(hi(c.L)+(s-j)*c.d,max(hi(c.a/2)+hi(f*z.c/2)
                    +(s-j)*z.x for z in c.menu['n']))
            enter('normal',ordinary(R.exact),ordinary(R.up))
        for flag in [False,True]:
            exact=R.mixed_baselines(c,int(pr),s,f,flag,False)
            stored=R.mixed_baselines(c,int(pr),s,f,flag,True)
            for j in range(2):
                enter('pair',exact[j],stored[j])
    for h,s,f,mn in critical:
        for secure in ([False,True] if h==2 else [h in (0,1)]):
            exact=R.other_pure(c,h,s,f,mn,secure,False,False)[2:]
            precise=R.other_pure(c,h,s,f,mn,secure,True,False)[2:]
            stored=R.other_pure(c,h,s,f,mn,secure,True,True)[2:]
            for (q,x),(u,y),(v,z) in zip(exact,precise,stored,strict=True):
                check(q==u==v and x<=y<=z,'critical bound order')
                enter('critical',x,z)
                enter('critical_extra_due_to_rounding',y,z)
                counts['coincident_J_strict']+=int(x<y)
    return {'count':dict(counts),'maximum_excess':{k:R.ratio(v) for k,v in max_change.items()}}


def economic_interfaces(c,base):
    # Compare the definitions used by the solver with the p3 constants above.
    # For parameterized quantities such as M we bind the formula, not one sample.
    anchors={}
    def need(k,pattern):
        text=(base/k).read_text()
        needle=' '.join(token_list(pattern))
        haystack=' '.join(token_list(text))
        check(needle in haystack, 'implementation formula',k,pattern[:80])
        anchors[k]=anchors.get(k,0)+1
    need('Rate/Interface.lean','''def classify (pr : Bool) (s : ℚ) : Kind :=
      if s < r then (if pr then .priority else .ordinary)
      else if s < R then (if pr then .highPri else .high)
      else if pr then .capPri else .capOrd''')
    need('Rate/Interface.lean','''def Signal.eligible (g : Signal) (k : Kind) :=
      k.low || (k == .high && g.notify)
      def Signal.role (g : Signal) (k : Kind) (actual : Bool) : Role :=
      if k.pr then if k == .priority && g.send && actual then .upgrade else .anchored
      else .ordinary''')
    need('Rate/Interface.lean','''def signal (miss : Bool) (j : Index) : Signal :=
       let (i,k) := coord j
       ⟨i != 0, k != 0, !miss && i != 0, if miss then 0 else fee i, fee k⟩''')
    need('Rate/Interface.lean','''def Action.bounds (z : Action) (k : Kind) (miss : Bool) : Prop :=
       0 ≤ z.vt ∧ z.vt ≤ z.v ∧ z.v ≤ vmax ∧ (k.cap = true → z.v = 0) ∧
       (k ≠ .priority → z.vt = 0) ∧ (miss = false → z.toSignal.eligible k = true → floorv ≤ z.v) ∧
       -5 ≤ z.K ∧ z.K ≤ 5 ∧ -5 ≤ z.D ∧ z.D ≤ 5 ∧ -5 ≤ z.N ∧ z.N ≤ 5''')
    need('Rate/Plans.lean',f'def bonusMax : ℚ := {c.gmax}')
    need('Rate/Plans.lean','''def pureBase : ℚ := 2*a/3 def bonusFloor : ℚ := 54/100''')
    need('Rate/Plans.lean','''def spend (c : ℚ) : ℚ :=
       max (max ((a+c+rate)/2) (a/3+c+rate))
       (max (3*(a+c)/8+rate) (max ((a+9*c)/12+2*rate) rate))''')
    need('Rate/Board.lean','''if k.pr && !ignore then (1-o)*(p.s-R*p.f) else 0''')
    need('Rate/Limits.lean','''def frac (x y d : ℕ) : Fr := ⟨x,y,d+1,Nat.succ_pos _⟩''')
    need('Rate/Check.lean','''def timeIndex (g : Signal) (b : Branch) : ℕ :=
      (if b.timing then (if g.send then 6 else 2) else 0) + 2*b.mode.val + b.second.toNat''')
    need('Rate/Mixed.lean','''def tripleCost (s : ℚ) :=
      max (K+doc) (a+max K (2*K/3+bonusMax-bonusFloor)-(b-o)*s)''')
    need('Core/Params.lean','''def tracks (x : Exposure) : ℚ :=
      Cfg.doc*x.X + 2*Cfg.doc*x.Ep + 2*Cfg.rate*x.Ea + 2*Cfg.rate*x.H2 +
       min (3*Cfg.rate) (2*Cfg.due)*x.H3''')
    need('Core/Recursion.lean','''def bins (M : ℕ) : ℕ := 10^8*M
      abbrev Slot (M : ℕ) := Fin (bins M ^ 3)
      def unitCost (M : ℕ) : ℚ := 1 / (bins M:ℚ)^2
      def depth (M : ℕ) : ℕ := depthMul * M
      def debit (M : ℕ) : ℚ := ν/(1+p*(bins M:ℚ))''')
    need('Joint/Window.lean','def breadth : ℕ := 10^15 def length : ℕ := 10^32')
    need('Joint/Regret.lean','def penalty : ℚ := 10 / breadth + 10*breadth / length')
    need('Joint/Budget.lean','-(Cfg.σ + 2*penalty)*total m.y ≤ m.due A (m.reply A) (see B)')
    need('Joint/Common.lean','(p.sendB = true → q.notify = true) ∧ p.allow ≤ q.hazard')
    need('Ledger/Implications.lean','''i = j ∨ sizable g P h Cfg.δ i j ∨
       i ∈ b.enabled ∧ (listArc b i j ∨ (subs g P h i).card ≤ maxSubs ∧ j ∈ subs g P h i)''')
    need('Ledger/Averages.lean','M.mix a₀ (M.reply a₀) ⟨i,hi⟩ (fun u => u.v)')
    need('Ledger/Quote.lean','def residue := Cfg.σ + 2*Smooth.penalty')
    need('Ledger/Desk.lean','''(2+Cfg.w)*(T-Y) - x.award + (9/10^7:ℚ)*T''')
    need('Ledger/Desk.lean','''Cfg.p*(9/10^7) + Cfg.p*residue + 5*Cfg.ε ≤ Cfg.ν''')
    need('Sale/Constants.lean','''abbrev r := Cfg.r abbrev p := Cfg.p abbrev ε := Cfg.ε
       abbrev massCap := Cfg.vmax abbrev quoteCap := Cfg.R abbrev π := Cfg.phys''')
    need('Sale/Constants.lean','''def units (h : ℕ) : ℕ := 2+2*10^24 + 4*h + 2*(h+1)*10^24''')
    need('Sale/Constants.lean','''refundCap = 2 + 2/ε + 4*Supply.Grades.mStar + 2/tiny''')
    need('Sale/Auction.lean','''def ceiling : ℚ := refundCap*r
       def tick : ℚ := ε / (10 * refundCap) def budget : ℕ := (10^24)^3*2*M^2''')
    need('Sale/Auction.lean','''def step := ε/(2*(m.size : ℚ)) def tol := ε*m.Y/m.size
       def rounds := budget*m.size def fuel := (2*m.size+1)*m.rounds''')
    need('Sale/Auction.lean','''def shown (s : I → ℚ) (i : I) := min (m.cap i) (s i)
       def award (s : I → ℚ) (i : I) := max 0 (π*m.shown s i*m.y i-m.tol)''')
    need('Sale/Auction.lean','''(∀ i ∈ t.names, 0 < m.award s i) ∧ π*t.cost < ∑ i ∈ t.names, m.award s i''')
    need('Sale/PriceGrowth.lean','''m.weights v ∧ (∀ i ∈ m.keys, m.cap i ≤ s i → v i = 0) ∧
       m.account (m.shown s) v w ≤ B''')
    need('Sale/PriceBound.lean','''p*(totalCost (m.sales g)/m.rounds) - J*(totalRefund w (m.sales g)/m.rounds)
       ≤ B + 5*ε*m.Y''')
    need('Sale/FiniteDesk.lean','''(z.1+1,fun i => min ceiling (z.2.1 i+d.step*truncate (clip
       (b.level (d.shown (recover d z.2.1)) i.val))),z.2.2)''')
    need('Supply/Prices.lean','net (g.publicTime P h i) (min 2 (s i)) τ')
    need('Supply/Prices.lean','max 0 (s i - Cfg.R * Pricing.fraction g P h i)')
    need('Supply/Limits.lean','def visits : ℕ := 10^24')
    need('Supply/Limits.lean','def mStar : ℕ := maximum cutoffAt')
    penalty=F(10,10**15)+F(10**16,10**32)
    residue=c.sigma+2*penalty
    epsilon=F(1,10**24)
    desk=c.p0*(F(9,10**7)+residue)+5*epsilon
    check(penalty<=F(1,10**13) and desk<R.NU, 'shifted common-response error')
    check(2*penalty < F(30,T), 'extra charge vs tolerance reserve')
    check(2*c.r>=c.R and c.p0*c.r/10<=1 and c.p0*c.vmax**2<=2
          and c.p0*c.vmax<=4 and c.p0*c.r**2<=4 and F(1,2)*2==1,
          'auction constants')
    return {'source_anchors':anchors,'penalty':R.ratio(penalty),
            'residue':R.ratio(residue),'desk_full':R.ratio(desk),
            'desk_slack':R.ratio(R.NU-desk),
            '30_ticks_minus_2penalty':R.ratio(F(30,T)-2*penalty)}


def prices_binding(c,rate,leaves):
    markets,critical={},{}
    for n,leaf in enumerate(leaves):
        part(c,leaf,n,rate/f'Part{n:03}.lean',markets,critical)
    print('LEAN CELLS PASS',len(markets),len(critical),flush=True)
    for name,table,make in [('Market',markets,market_text),('Critical',critical,critical_text)]:
        files=sorted(rate.glob(name+'[0-9][0-9][0-9].lean'))
        check(len(files)*3==len(table),'number of bounds',name)
        labels=list(table)
        for i,path in enumerate(files):
            text=path.read_text()
            payload='\n'.join(make(c,*labels[n],n) for n in range(i*3,i*3+3))
            actual=text[text.index('def '+name.lower()):text.index('end R65.Rate.Tables')]
            same(actual,payload,path.name)
        print('LEAN BOUNDS PASS',name,len(table),flush=True)
    return {'stored_bounds':bounded_supports(c,markets,critical),'markets':len(markets),'critical':len(critical),
            'market_values':6*len(markets),'critical_values':5*sum(1+(k[0]==2) for k in critical),
            'banks':sum(len(l.corners) for l in leaves),'padded_banks':3*len(leaves),
            'leaf_cross_proofs':6*len(leaves),'leaf_setup_proofs':len(leaves)}

def roots_binding(c,rate,records):
    stream=iter(records)
    rank=Counter()
    n=0
    pointers=[]
    definitions=[]
    for h,x in R.seeds(c):
        kind=KIND[h]
        tag=f'{h}_{rank[h]}'
        rank[h]+=1
        root='root'+tag
        path=rate/('Root'+tag+'.lean')
        pointers.append('Tables.'+root)
        parts=[]
        body=[]
        def rebuild(points):
            nonlocal n
            entry=next(stream)
            if type(entry) is not int:
                parts.append(f'import RP.SF165.Rate.Part{n:03}')
                n+=1
                return f'part{n-1}'
            l,r=divmod(entry,4)
            code='line' if len(points)==2 else {1:'xy',2:'xz',6:'yz'}[entry]
            mid=tuple((a+b)/2 for a,b in zip(points[l],points[r]))
            a,b=[rebuild(points[:i]+(mid,)+points[i+1:]) for i in [l,r]]
            name=f'bisection{tag}_{len(body)}'
            body.append(f'def {name} : Checked .{kind} (tri {tri_points(points)}) := '
                        f'Checked.join .{code} {a} {b} (by decide +kernel)')
            return name
        last=rebuild(x)
        target=f'{root} : Checked .{kind} (tri {tri_points(x)})'
        definitions.append(target)
        body.append('def '+target+' := '+last)
        text=path.read_text()
        same(text.split('namespace')[0],'\n'.join(parts),'root imports '+tag)
        same(text[text.index('def '):text.index('end R65.Rate.Tables')],'\n'.join(body),path.name)
    same(within((rate/'P3.lean').read_text(),'def p3 : Atlas := Frame.toAtlas','end R65.Rate'),
         render(pointers),'P3')
    same(within((rate/'Frame.lean').read_text(),'structure Frame where','private def reframe'),
         '\n'.join(definitions),'Frame')
    check(next(stream,None) is None and n==243,'root coverage')
    return {'roots':len(pointers),'parts':n,'splits':n-len(pointers)}


def manifest(rate,core,interfaces):
    files=sorted(rate.glob('*.lean'))
    check(len(files)==493,'Rate file count')
    result={}
    for path in files+sorted(core.glob('*.lean'))+interfaces:
        check(path.is_file() and not path.is_symlink(),'bound source',path)
        result[str(path.relative_to(rate.parent))]=R.digest(path)
    return result


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--lean',type=Path,default=DEFAULT)
    p.add_argument('--source',type=Path,default=R.C21)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--manifest',type=Path,required=True)
    args=p.parse_args()
    rate=args.lean/'Rate'
    core=args.lean/'Core'
    files=args.source/'checks'
    interfaces=sorted((args.lean/'Joint').glob('*.lean'))
    for root,names in [('Ledger','Desk Averages Implications Quote'),
                       ('Sale','Constants Auction FiniteDesk PriceBound PriceGrowth Truncated ActualSales'),
                       ('Supply','Limits Prices')]:
        interfaces.extend(args.lean/root/(stem+'.lean') for stem in names.split())
    initial=manifest(rate,core,interfaces)
    params=files/'parameters.json'
    data=files/'records.tsv'
    clock=files/'clock.txt'
    c=R.Contract(json.loads(params.read_text(), object_pairs_hook=R.nodup))
    c.static_tests()
    env=params_binding(c,(core/'Params.lean').read_text(),clock.read_text())
    result={'menus':menu_binding(c,rate/'Menu.lean'),'pairs':axis_binding(c,rate),
            'powers':powers(c,(core/'Powers.lean').read_text(),clock.read_text(),env),
            'params':{k:str(v) for k,v in env.items()}}
    result['economics']=economic_interfaces(c,args.lean)
    print('LEAN AXES, PLANS, POWERS PASS',len(env),result['powers']['chain_nodes'],flush=True)
    records=list(R.read_records(data))
    leaves=list(R.forest(c,records))
    result['division']=roots_binding(c,rate,records)
    print('LEAN CHARTS PASS',result['division'],flush=True)
    result['prices']=prices_binding(c,rate,leaves)
    check(initial==manifest(rate,core,interfaces),'source changed during check')
    args.manifest.write_text(''.join(f'{v}  {k}\n' for k,v in sorted(initial.items())))
    result['hashes']={x.name:R.digest(x) for x in (params,data,clock,Path(__file__),
                          Path(__file__).with_name('replay.py'),args.manifest)}
    args.out.write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')
    print('LEAN SOURCE BINDING PASS',len(initial),R.digest(args.manifest))


if __name__=='__main__':
    main()
