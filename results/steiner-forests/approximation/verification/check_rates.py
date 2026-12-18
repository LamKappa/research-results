"""Independent rational checks of the six response tables in RP/Receipt.
The price and sharing formulas are those in the paper. Run without -O."""
from collections import Counter
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
STAGE = HERE.parent
RECEIPT = STAGE / "formal" / "RP" / "Receipt"
SCALE = 2_100_000_000_000_000
r, z, p, Q, omega, h, gamma, psi, b0, b2, b3, b4, chi = map(
    F, ("1.6885", ".80694", ".50674", ".196", ".119", ".071", ".03", ".23",
        ".586", ".171", ".079", ".164", ".0001")
)
J, k, W, C = p*r, 1-z*z, 2*z*z-2*p, 2*z*z-p
beta = 1-Q-omega
plans = {
    name: tuple(map(F, vals))
    for name, vals in {
        "left": (".070", "0", ".098"),
        "mid": (".040", ".132", ".0873"),
        "right": ("0", ".272", ".0477"),
    }.items()
}
N, N5 = max((k+omega*p)/2, k/3+omega*p), (2*k+2*omega*p)/5
u_start, u_slope = F(".634"), F(".417")
u_cap = u_start+u_slope*p
zero, one = F(0), F(1)


def offer(s):
    return min(p, max(zero, (s-F(".605"))/F(".472")))


def u(s):
    return min(p, max(zero, (s-u_start)/u_slope))


def rates(D):
    P, R = 3*h*D, 4*gamma*D
    return (
        P, R,
        max(P, R, *(c+(4*a+b)*D for a,b,c in plans.values())),
        max(P, R, *(2*c/3+(4*a+b)*D for a,b,c in plans.values())),
    )


def rho(q, m):
    return (1-psi)/(q-2*m)+psi/3


class Parser:
    def __init__(self, source):
        self.tokens = re.findall(r"[.]\w+|\w+|[()\[\]⟨⟩,]", source)
        assert re.sub(r"\s+", "", source) == "".join(self.tokens), source[:100]
        self.i = 0

    def peek(self):
        return self.tokens[self.i]

    def take(self, expected=None):
        value = self.peek()
        self.i += 1
        assert expected is None or value == expected, (value, expected)
        return value

    def scale(self):
        self.take("sc")
        return F(int(self.take()), SCALE)

    def number(self):
        if self.peek() == "0":
            self.take()
            return zero
        self.take("(")
        self.take("fr")
        a, b = int(self.take()), int(self.take())
        self.take(")")
        assert b > 0
        return F(a,b)

    def response(self):
        self.take("⟨")
        v = self.number()
        self.take(",")
        l = self.number()
        self.take(",")
        t = self.number()
        self.take("⟩")
        return v,l,t

    def segment(self):
        self.take("⟨")
        end = self.scale()
        self.take(",")
        rule = self.take()
        if rule == "some":
            rule = self.take()[1:]
            assert rule in plans
        else:
            assert rule == "none"
        self.take(",")
        low = self.response()
        self.take(",")
        high = self.response()
        self.take("⟩")
        return end,rule,low,high

    def tree(self):
        kind = self.take()
        if kind == "(":
            tree = self.tree()
            self.take(")")
            return tree
        if kind == ".leaf":
            self.take("[")
            segments = [self.segment()]
            while self.peek() == ",":
                self.take(",")
                segments.append(self.segment())
            self.take("]")
            return kind,segments
        if kind in {".price", ".level"}:
            self.take("(")
            split = self.scale()
            self.take(")")
            return kind,split,self.tree(),self.tree()
        assert re.fullmatch(r"cell\d{4}", kind), kind
        return "raw", kind


def parsed(source):
    parser = Parser(source)
    tree = parser.tree()
    assert parser.i == len(parser.tokens)
    return tree


def parse_all():
    raw = {}
    for shard in sorted(RECEIPT.glob("Raw*.lean")):
        pattern = r"def (cell\d{4}) : Tree := (.*?)\ntheorem \1_ok : \1.verify ⟨sc (\d+),sc (\d+),sc (\d+),sc (\d+),(true|false),\.(\w+)⟩ = true := by decide \+kernel"
        text = shard.read_text()
        matches = re.findall(pattern, text, re.S)
        assert len(matches) == text.count("def cell") == text.count("decide +kernel"), shard
        for name, expr,a,b,c,d,priority,mode in matches:
            assert name not in raw
            raw[name] = parsed(expr), tuple(F(int(i), SCALE) for i in (a,b,c,d))+(priority=="true",mode)
    grid = (RECEIPT / "Grid.lean").read_text()
    tops = {}
    for name,expr in re.findall(r"def (\w+)Tree : Tree := (.*?)\ntheorem \1Raw", grid, re.S):
        assert name not in tops
        tops[name] = parsed(expr)
    assert len(raw)==309 and len(tops)==6
    return raw,tops


def endpoints(box, x, rule, ans, counts, worst):
    a,b,c,d,priority,state = box
    v,l,t = ans
    def require(group, gap):
        counts[group] += 1
        if group not in worst or gap < worst[group]:
            worst[group] = gap
        assert gap >= 0, (group, gap, box, x, rule, ans)

    for gap in (v,1-v,l,beta-l,t,v-t):
        require("range",gap)
    if not priority:
        assert t==l==0
    if state=="absent":
        assert l==0
    assert 0 <= offer(a) <= offer(b) <= p and 0 <= u(a) <= u(b) <= p
    exact_floor = min(s-u(s) for s in [a,b]+([u_cap] if a <= u_cap <= b else []))
    D = 0 if state=="openQ" else offer(b)
    e = x*exact_floor if state=="openQ" else exact_floor if state=="closed" else zero
    g = (1-x)*a+x*u(a) if state=="openQ" else zero
    G = g if state=="openQ" else offer(a)
    money = max(zero,a-p*d) if priority else zero
    require("1.1", (J-b)*v-Q*max(0,p-G)-l*max(0,p-money))
    require("1.2", Q*g+l*money-b*v+W)
    require("1.3", 2*p*omega+Q*min(p,g)+l*min(p,money)-b*v+W)
    P,R,M,U = rates(D)
    if state!="absent":
        H,B = a-p+(J-a)*v, W+(1-v)*a
        I, Is = min(H,B), min(H-omega*(b-p),B-omega*b)
        for req in (k/3+U,k/2+P,2*k/3+2*h*D-h*e):
            require("2.common",I-req)
        for a1,b1,c1 in plans.values():
            require("2.plan",I-((k+c1)/2+(3*a1+b1)*D-a1*e))
            require("2.plan",I-(2*(k+c1)/5+(4*a1+b1)*D))
        thin,wide=N+3*gamma*D-gamma*e,N5+4*gamma*D
        if priority:
            require("3b.floor", Is-wide)
            for f in (c,d):
                require("3b.line",Is-(f*thin+(1-f)*wide))
        else:
            require("3a.floor",Is-(max(N5,k/3+omega*p)+4*gamma*D))
            require("3a.thin",Is-thin)
        if rule=="none":
            assert priority and D==0, (box,rule)
            require("4.anchor",H-k)
            require("4.anchor",B+omega*p-k)
        else:
            a1,b1,c1=plans[rule]
            require("4.plan",I-(k-c*c1+4*a1*D-b1*e))

    def gain(weight):
        return max(zero,weight-chi)*a

    def amount(share):
        return W-b*v+J*((v-t)*share+t*(1-d))

    back=W+C-b*v-J*d*t
    require("7.M",back-M)
    for m in range(3):
        for n in range(3-m):
            j = m+n
            alpha = (b2/2 if priority and j>0 else 0)+(b3 if m==2 or m==1 and priority else 0)
            alpha += b4/(2**(2-m)) if j==2 else 0
            due = k*(m+4)/6
            L = m*M+n*P
            draws = [
                L-gain(alpha),
                L+due+(U if j<2 else 0)-gain(alpha+b0),
            ]
            if j<2:
                draws.append(L+due+R-gain(alpha+b0-omega))
            if j==2 and m>0 and not priority:
                draws.append((m-1)*M+n*P+due+R-gain(alpha+b0-omega))
            share = one if not priority and j>0 else rho(5,m)
            for requirement in draws:
                require("5/6",amount(share)-requirement)
                require("7.5",back-requirement)
    if not priority:
        for m in (1,2):
            due = k*(m+4)/6
            draws = [zero,due+(U if m==1 else 0)-gain(b0)]
            if m==1:
                draws.append(due+R-gain(b0-omega))
            for requirement in draws:
                require("6.weak",amount(rho(5,m))-requirement)
                require("7.weak",back-requirement)
    for m in range(4):
        left = W+C-b*v+J*v*rho(7,m)
        require("8.base",left-(m*M+(3-m)*P))
        shifted = m*M+((2-m)*P+U if m<3 else 0)+k*(m+6)/9
        require("8.shifted",left+gain(b0-omega)-shifted)


def run():
    raw,tops=parse_all()
    inspected=Counter()
    tested=Counter()
    worst={}
    tree_stats={}
    def walk(tree,box,stats):
        kind,value,*children=tree
        a,b,c,d,priority,mode=box
        assert 0<=a<=b<=J and 0<=c<=d<=1
        if kind=="raw":
            inspected[value]+=1
            node, saved_box=raw[value]
            assert saved_box==box
            stats["blocks"]+=1
            walk(node,box,stats)
        elif kind==".price":
            assert a<=value<=b
            walk(children[0],(a,value,c,d,priority,mode),stats)
            walk(children[1],(value,b,c,d,priority,mode),stats)
        elif kind==".level":
            assert c<=value<=d
            walk(children[0],(a,b,c,value,priority,mode),stats)
            walk(children[1],(a,b,value,d,priority,mode),stats)
        else:
            assert kind==".leaf" and not children
            stats["rectangles"]+=1
            start=zero
            for end,rule,lo,hi in value:
                assert start<=end<=one
                endpoints(box,start,rule,lo,tested,worst)
                endpoints(box,end,rule,hi,tested,worst)
                start=end
                stats["segments"]+=1
                if rule=="none" and mode!="absent":
                    stats["anchor_segments"]+=1
            assert start==one

    for prefix in ("single","high"):
        for name,mode in (("Open","openQ"),("Closed","closed"),("Absent","absent")):
            priority=prefix=="high"
            label=prefix+name
            stat=Counter()
            walk(tops[label],(zero,J,zero if priority else one,one,priority,mode),stat)
            tree_stats[label]=dict(stat)
    assert set(inspected)==set(raw) and all(count==1 for count in inspected.values())
    rectangles = sum(s["rectangles"] for s in tree_stats.values())
    segments = sum(s["segments"] for s in tree_stats.values())
    assert rectangles>0 and segments>=rectangles
    P,R,M,U=rates(p)
    assert 0<k<J-p and W>0 and k<W+omega*p and J<min(1,2*p)
    assert C>=M>=U>=P and W+C>=J and W+2*C-J>=4*M
    assert (b0-omega-chi)*J>=k and (1-Q)*p>=J*(b2/2+b3+b4)
    return {
        "tree_stats":tree_stats, "raw_blocks":len(raw), "rectangles":rectangles,
        "segments":segments, "endpoints":2*segments,
        "checks_by_formula":dict(tested),
        "minimum_exact_conservative_slack":{key:str(value) for key,value in worst.items()},
        "receipt_data_sha256":{
            f.name:hashlib.sha256(f.read_bytes()).hexdigest()
            for f in sorted(list(RECEIPT.glob("Raw*.lean"))+[RECEIPT/"Grid.lean"])
        },
    }


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Please run without Python optimization flags.")
    print(json.dumps(run(),ensure_ascii=False,sort_keys=True,indent=2))
