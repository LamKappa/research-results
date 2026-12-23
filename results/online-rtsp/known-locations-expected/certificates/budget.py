"""Verify the profile domain, saved columns, exact interval tests and error budget.

This pass treats the aggregate prices as input. The two C++ passes in replay.py
regenerate those prices. Only the full check also verifies the time grids.
"""
import collections
import hashlib
import json
import math
import re
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CLOCK = 3_200_000_000_000
UNIT = 10**9
Q = 819_200
M = Q << 89
ALPHA = F(13, 100) - F(1, 2_000_000)
HALF = F(1, 2)
INDEX_ID = 'ae4615ba15b06210ac7ba6002fc194ed69b9e418a462dfb3f6f6cdafa9708eaa'
SCALAR_ID = 'fd4e1543c7bd69f15d8283f824ef4a0933dc6cd9f6e395233033912993614da7'
FAMILIES = {2, 3, 4, 13, 17, 19}
TOTALS = [914765, 3669306978, 5778864933, 458798148692, 5582806]


def require(condition, what):
    if not condition:
        raise ValueError(what)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def blob(path):
    require(path.is_file() and not path.is_symlink() and path.stat().st_size < 2**21, path.name)
    return path.read_bytes()


def ratio_up(a, b):
    require(a >= 0 and b > 0, "division domain")
    return (a + b - 1) // b


def sqrt_up(x):
    scale = 1 << 160
    a = math.isqrt((x * scale**2).__floor__())
    require(a*a <= x*scale**2 < (a+1)**2, "square root")
    return F(a + 1, scale)


def limits():
    """All sums use OPT as the unit. The square roots are rounded outwards."""
    tau, diameter = F(1, 10**20), F(1, 10**110)
    theta = F(2, (1 << 75)-1)
    span, e = 1 + 6*tau, 3*tau
    local = 3*span/2
    require(4*theta+5*tau <= 6*tau and 2*theta+2*tau+2*diameter <= e, "geometry")
    require(4*theta+5*tau+2*diameter <= 8*tau, "excess")
    require(M == 25*2**104 and M % Q == 0 and M < 2**109, "first sweep")
    require(41*(1+F(2*M, 3))+F(8, 3)+F(1, M) < 64*M, "second sweep")
    require(64*M*M < 2**224 and (1+55+130+70) == 256, "tape")
    for pieces, bits, exponent, pairs in [(M, 130, 56, True), (64*M*M, 70, 26, False)]:
        short_lists = 130*(pieces+1)**2 * pieces**64
        events = 2 * (short_lists + (short_lists**2 if pairs else 0)) + 1
        require(events < (1 << 15000), "test-family size")
        require(F(2**bits, 2**(2*exponent+3)) == 32768 > 15101, "product potential")
    packets = 10**55
    omega = 1000*(local/packets + packets*diameter)
    small = 1000*e + 10**5*(local+span)/M + 100*(M+12)*omega + 10**4*M*M*diameter + 20*tau
    ordinary = small + 5*tau + 2*e + 8*tau*(1+ALPHA)
    require(small < F(1, 10**10) and ordinary < F(1, 10**9), "ordinary error")
    sigma, cutoff = local/M+2*diameter, F(1, 2**64)
    variance = 64*cutoff + F(4096, M) + F(3, 2**56)
    first = 8*(640*sigma/cutoff + span*(cutoff + sqrt_up(variance))) + 20*sqrt_up(F(2*M))*sigma
    tail = 41*(local+2*M*diameter) + 2*tau
    second = 8*span*(F(1, 2**26) + F(2, 3)**64) + tail/2**99
    phase = ((2*local+11*span)*16000*300*5 + 4*(3*span+2+6*tau))/2**55
    require(first < F(55, 10**9) and second < F(12, 10**8), "permutation error")
    require(phase < F(1, 10**8) and first+second+phase < F(2, 10**7), "finite bits")
    direct = 1 + span*F(9, 8)
    total = (2+ALPHA)*span + F(1, 10**9) + F(2, 10**7)
    require(direct < total < F(213, 100), "final margin")
    require(3*Q*CLOCK < 2**63, "clock product")
    require((1 << 58)*(4*4800*Q//3)**2 < 2**124, "stationary point")
    require(2*20001*12*2**27*3*CLOCK*10**7 < 2**114, "time differences")
    return dict(ordinary=ordinary, first=first, second=second, phase=phase,
                direct=direct, combined=total, gap=F(213, 100)-total)


def parse_index(data):
    rows = data.decode('ascii').splitlines()
    require(len(rows) == 55 and rows[0].split() ==
            'name lo_ppm hi_ppm rho_per_mille profile_sha256 columns_sha256'.split(), "index")
    profiles = {}
    edge = 0
    for line in rows[1:]:
        key, l, r, z, a, b = line.split('\t')
        require(re.fullmatch(r'[ABCT][0-9]{1,2}', key) and key not in profiles, "table name")
        require(all(re.fullmatch('[a-f0-9]{64}', d) for d in (a,b)), "table digests")
        l, r, z = int(l), int(r), int(z)
        require(edge == l < r <= 10**6 and 1 <= z <= 1000, "interval gap or overlap")
        profiles[key] = (l, r, z, a, b)
        edge = r
    require(key == 'C2' and (l, r, z) == (480000, 1000000, 1000), "last interval")
    return profiles


def integer_fields(row):
    # Canonical nonnegative base-ten integers. This also protects the native readers.
    v = row.split(' ')
    require(all(x and len(x) <= 18 and x.isdigit() and (x == '0' or x[0] != '0') for x in v),
            "integer syntax")
    return list(map(int, v))


def read_profile(index, data):
    rows = iter(data.decode('ascii').splitlines())

    def take():
        return integer_fields(next(rows))

    require(take() == [16401], "format")
    lo, hi, z, d, tiny, inside, outside, resolution, n, mesh, m = take()
    require((lo, hi, z) == tuple(index[:3]) and 0 <= lo < hi <= 10**6 and 1 <= z <= 1000, "header")
    require(1000 <= d <= tiny <= 10**6 and d <= 100000, "length mesh")
    require((inside, outside, m) == (18, 32, 80), "rows and bands")
    require(500 <= resolution <= 5000 and n in (2560, 4000) and mesh in (160, 180), "mesh")
    require(CLOCK % resolution == CLOCK % n == n % m == 0, "divisibility")
    p0 = F(lo+1500*z, 10**6)
    p1 = F(ratio_up(10*(hi+1500*z)*(d+1), d), 10**7)
    require(HALF <= p0 <= F(5, 2) and p0 <= p1 <= 3, "period range")
    require(p1*d >= F(hi+1500*z, 10**6)*(d+1), "period dilation")
    require(inside+outside+resolution*p0 < 16000, "phase count")
    if hi == 10**6:
        require(z == 1000 and lo == 480000 and p1 >= F(5, 2), "one occurrence")
    nc, nb, nk = take()
    require(0 < nc <= 300 and 0 <= nb <= 2500 and 2 <= nk < 40000, "array sizes")
    ops = []
    for _ in range(nc):
        f, fraction, eta, theta = take()
        require(f in FAMILIES and fraction % 50 == 0 and fraction <= 1000, "action")
        require(eta <= 150 and theta <= 120, "parameters")
        if f == 4:
            require(fraction <= 900, "moving prices")
        if f > 4:
            require(100 <= fraction <= 900 and eta <= 140 and theta <= (100 if f == 17 else 0),
                    "restart parameters")
        ops.append((f, fraction, eta, theta))
    bands = []
    for _ in range(nb):
        cut, start, end, weight = take()
        require(0 < cut <= start < end <= m and cut*100 <= 89*m, "band")
        require(2000*cut < 3*z*m and 0 < weight <= UNIT, "cut and weight")
        bands.append((cut, start, end, weight))
    require(sum(row[-1] for row in bands) <= UNIT, "band mass")
    last = 0
    used = collections.Counter()
    for j in range(nk):
        length, = take()
        require(last < length <= 150000000 and (j or length == tiny), "knot")
        last = length
        for _ in range(inside+outside):
            size, *pairs = take()
            require(size <= nc and len(pairs) == 2*size and sum(pairs[1::2]) <= 10**7, "ticket mass")
            prev = -1
            for op, count in zip(pairs[::2], pairs[1::2]):
                require(prev < op < nc and count > 0, "ticket support")
                used[ops[op][0]] += 1
                prev = op
    require(last == 150000000 and next(rows, None) is None, "last knot or trailing row")
    return (lo, hi, z, d, tiny, n, m), bands, ops, mesh, used


def aggregate(cfg, bands, data, scalar):
    """Test both endpoints and the interior minimum of the income inequality."""
    lines = iter(data.decode('ascii').splitlines())

    def get(label):
        tag, fields = next(lines).split(' ', 1)
        require(label == tag, "column label")
        return integer_fields(fields)

    require(get('PROFILE') == list(cfg), "different configuration")
    low, high, index, peak = get('CASH')
    counts = get('SAMPLES')
    lo, hi, rho, d, tiny, n, m = cfg
    reps = set()
    a = tiny
    while True:
        reps.add(a)
        if a == 150000000:
            break
        b = min(150000000, a*(d+1)//d)
        require(a < b and d*b <= (d+1)*a, "length cover")
        a = b
    require(0 < low <= high and peak >= 3*high and index in reps, "income")
    require(len(counts) == 5 and len(reps) == counts[0], "representative count")
    require(len(scalar) == 14 and scalar[:4] == counts[:3]+[counts[4]], "scalar count")
    require(scalar[5:9] == [low, high, index, peak], "scalar income")
    require(3*scalar[10]+2*scalar[11] == peak and scalar[9] in reps, "same-row peak")
    shift = F(3*rho, 2000)
    gamma = F(peak - 3*low, 2*UNIT)
    endpoints = []
    for x in (lo, hi):
        reference, earned, surcharge, first, total = get('END')
        column = get('PRICES')
        require(reference == x and len(column) == n and sum(column) == total, "column sum")
        require(scalar[12] <= scalar[13] == first == column[0], "first price")
        # External bands use the left endpoint. A one-bin band has no slack debit.
        external = [0]*n
        beta_mass, debit = 0, 0
        for cut, a, b, weight in bands:
            beta_mass += cut*weight
            if b-a > 1:
                debit += ratio_up(weight*x*min(3*rho*(b-a), 2000*cut), 4*UNIT*(b-a))
            for j in range(b*n//m):
                if j*m < cut*n:
                    add = ratio_up(weight*cut, m)
                elif j*m < a*n:
                    add = ratio_up(weight*cut, 2*m)
                else:
                    add = ratio_up(weight*cut*(x*n*m + (b*n-j*m)*10**6), 2*10**6*n*m*(b-a))
                external[j] += add
        require(debit == surcharge and earned == x*beta_mass//(2*10**6*m), "band accounts")
        require(all(2*v <= c for v, c in zip(external, column)), "external column too low")
        pressure = F(first+2*surcharge, 2*UNIT)+gamma
        value = F(3*low+2*earned, 2*UNIT)-F(total, 2*n*UNIT)
        endpoints.append((value, pressure))
    require(next(lines, None) is None, "trailing column row")
    l, r = F(lo, 10**6), F(hi, 10**6)
    (a0, b0), (a1, b1) = endpoints
    if hi == 10**6:
        # C2 freezes only income and costs. The actual period continues to increase.
        r = F(3)
        a1, b1 = a0, b0
    slope = (a1-a0)/(r-l)
    center = (HALF-ALPHA*(1+shift)-slope)/(2*ALPHA)
    at = min(r, max(l, center))
    minimum = a0 + (at-l)*slope - (at+shift)*(HALF-ALPHA*(1+at))
    # Re-evaluate the quadratic after expanding in powers of x.
    def gap(x):
        return ALPHA*x*x - 2*ALPHA*center*x + a0 - slope*l - shift*(HALF-ALPHA)
    require(gap(at) == minimum and 0 <= minimum <= min(gap(l), gap(r)), "income test")
    room = 1+ALPHA - max(b0/(l+shift), b1/(r+shift))
    require(room >= 0, "pressure test")
    return dict(left=l, right=r, critical=at, income_room=minimum,
                normalized_pressure_room=room, gamma=gamma, count=counts)


def check_data(directory=ROOT):
    for folder in ('profiles','outputs'):
        require(not (directory/folder).is_symlink(), "linked input folder")
    data = blob(directory/'index.tsv')
    require(digest(data) == INDEX_ID, "index digest")
    tables = parse_index(data)
    for folder in ('profiles','outputs'):
        require({f.name for f in (directory/folder).iterdir()} == {k+'.txt' for k in tables},
                "file set "+folder)
    scalar_bytes = blob(directory/'scalar-check.txt')
    require(digest(scalar_bytes) == SCALAR_ID, "scalar digest")
    scalar_rows = scalar_bytes.decode('ascii').splitlines()
    require(len(scalar_rows) == len(tables)+2, "scalar file size")
    actions, summaries = {}, {}
    used = collections.Counter()
    for row, (name, spec) in zip(scalar_rows[1:-1], tables.items()):
        key, fields = row.split(' ', 1)
        require(key == name, "scalar row order")
        profile = blob(directory/'profiles'/(name+'.txt'))
        columns = blob(directory/'outputs'/(name+'.txt'))
        require((digest(profile), digest(columns)) == spec[3:], "input hash "+name)
        cfg, bands, ops, mesh, positive = read_profile(spec, profile)
        used.update(positive)
        summaries[name] = aggregate(cfg, bands, columns, integer_fields(fields))
        actions[name] = (ops, mesh)
    require(set(used) == FAMILIES, "action families")
    totals = [sum(vals) for vals in zip(*(u['count'] for u in summaries.values()))]
    require(totals == TOTALS, "aggregate counts")
    least = min(summaries, key=lambda k: summaries[k]['income_room'])
    tight = min(summaries, key=lambda k: summaries[k]['normalized_pressure_room'])
    value = summaries[least]['income_room']
    slack = summaries[tight]['normalized_pressure_room']
    require((least, value) == ('A0', F(2402375921, 4000000000000)), "minimum income")
    require((tight, slack) == ('T02', F(34885140643, 1292714000000)), "minimum pressure slack")
    return dict(totals=totals, income_band=least, pressure_band=tight, income_room=value,
                normalized_pressure_room=slack, errors=limits(), bands=summaries), actions


def encode(value):
    return json.dumps(value, sort_keys=True, indent=2, default=str)+'\n'


if __name__ == '__main__':
    print(encode(check_data()[0]), end='')
