"""Small reproducible illustrations for the proof. No instance-performance estimate.

Run from any working directory with Python 3.11 or newer and assertions enabled.
The three-stop schedule is a test of the projection in Lemma 1. It does not
implement the full group construction, the large row table or the policy of T1.
"""
from fractions import Fraction as Q
from itertools import permutations, product
from math import floor
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O")

PROFILES = Path(__file__).resolve().parent / 'certificates' / 'profiles'


def ticket_row(name, representative, row):
    """Read two length knots and floor after combining both interpolation terms."""
    data = iter((PROFILES / (name + '.txt')).read_text(encoding='ascii').splitlines())

    def integers():
        return list(map(int, next(data).split()))

    assert integers() == [16401]
    lo, hi, z, d, base, inner, outer, na, nv, nf, m = integers()
    assert 0 <= row < inner + outer
    while base < representative:
        base = min(150000000, base + base//d)
    assert base == representative
    op_count, band_count, knots = integers()
    actions = [tuple(integers()) for _ in range(op_count)]
    for _ in range(band_count):
        integers()
    previous = None
    for _ in range(knots):
        knot, = integers()
        entries = [integers() for _ in range(inner + outer)][row]
        assert len(entries) == 1 + 2*entries[0]
        counts = dict(zip(entries[1::2], entries[2::2]))
        if knot == representative:
            return actions, counts
        if knot > representative:
            left, earlier = previous
            out = {}
            for k in sorted(set(earlier) | set(counts)):
                total = earlier.get(k,0)*(knot-representative) + counts.get(k,0)*(representative-left)
                if total >= knot-left:
                    out[k] = total//(knot-left)
            return actions, out
        previous = knot, counts
    raise ValueError('missing bracketing knots')


def profiles():
    actions, counts = ticket_row('A0',500000,18)
    assert counts == {22:10**7} and actions[22] == (13,500,30,0)
    r = Q(1,200)
    m = Q(386,1000)*r
    p1 = -floor(-Q(583,1000)*Q(3501,3500)*10**7)/Q(10**7)
    right = m + Q(1,5000)
    windows = [(right+k*p1-m,min(Q(1),right+k*p1)) for k in range(2)]
    assert p1 == Q('0.5831666') and right+2*p1-m >= 1
    assert [b-a for a,b in windows] == [m,m]
    q = floor(8192*2*m/r)
    trimmed = 2*m - r*q/8192
    assert q == 6324 and trimmed == Q(7,51200000)
    print('A0', 'quota',q,'of 8192, widths after trimming',m-trimmed,m)

    _, counts = ticket_row('T50',4625215,33)
    weights = list(counts.values())
    assert weights == [760392,223875,1773946,117397,7106070,18316]
    n = 8079716027477
    period = Q(2**55,2500*n)
    x = period - Q(3*937,2000)
    assert Q('0.366333') < x < Q('0.39')
    assert Q(2**55,2500)/period == n
    targets = [Q(1750*n*w,1751*10**7) for w in weights]
    gain = sum(t-floor(t) for t in targets)
    assert gain == Q(5246333,1030000) > 5
    print('T50', 'accumulated rounding in empty action, in index units',gain)


def delay():
    a, b = Q(1,10), Q(3,10)
    cost = lambda y: Q(1,5)/(1-y)
    assert (cost(a)+cost(b))/2 == Q(16,63) > cost((a+b)/2) == Q(1,4)
    carried, remaining, budget = Q(1,5), Q(3,5), Q(2,5)
    scan = budget/(carried+remaining)
    movement = remaining*scan
    actual = max(0,carried + movement-budget) + remaining-movement
    assert actual == Q(2,5)
    # A batch total misses the delay when the second slot cannot start early.
    spent = [0,2]
    balance = 0
    for value in spent:
        balance = max(0,balance+value-1)
    assert balance == 1 and max(0,sum(spent)-2) == 0
    print('Local examples', 'mean price',Q(16,63),'actual remaining provision',actual)


# Site 0 is the depot. Known service times are 4 at site 2 and 2 at site -1.
duration = {0:0, 2:4, -1:2}
half = {a:b//2 for a,b in duration.items()}


def leg(a,b,shadow):
    if a == b:
        return 0
    return abs(a-b) + (half[a]+half[b] if shadow else 0)


def earliest(order,dates,shadow):
    loc, t = 0, 0
    for site in order:
        t += leg(loc,site,shadow)
        t = max(t,dates[site]+half[site]) if shadow else max(t,dates[site])+duration[site]
        loc = site
    return t+leg(loc,0,shadow)


def trace(dates):
    """Transit at 2, then serve -1 and 2 on the shadow route. Times are exact."""
    last, physical, virtual = 0,0,0
    done, recorded = set(), set()
    logs = []
    for site, official in [(2,False),(-1,True),(2,True)]:
        q = half[site]
        enter = virtual + leg(last,site,True)
        leave = max(enter,dates[site]+q) if official else enter
        if official:
            recorded.add(site)
        arrival = physical+leg(last,site,False)
        start = None
        finish = arrival
        if site not in done and dates[site] <= leave:
            start = max(arrival,dates[site])
            finish = start+2*q
            done.add(site)
        physical = max(finish,leave+q)
        lag = physical-(leave+q)
        assert recorded <= done and lag <= sum(half[u] for u in done-recorded)
        logs.append((site,enter,leave,arrival,start,physical,lag))
        last, virtual = site, leave
    physical += leg(last,0,False)
    virtual += leg(last,0,True)
    assert len(done) == len(recorded) == 2 and physical == virtual
    return logs,physical


def projection():
    for rx,ry in product(range(19),repeat=2):
        dates = {2:rx,-1:ry}
        for order in permutations(dates):
            assert earliest(order,dates,False) == earliest(order,dates,True)
        trace(dates)
    print('Projection', '361 fixed calendars, both offline orders and a three-stop simulation')
    events,end = trace({2:4,-1:9})
    assert [row[-1] for row in events] == [2,2,0] and end == 20
    print('site, shadow arrival/departure, real arrival/service start/departure, lag')
    for row in events:
        print(*row)
    print('return',end)


if __name__ == '__main__':
    profiles()
    delay()
    projection()

