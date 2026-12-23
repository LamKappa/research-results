"""Codebook for the 96-bit multiplier records in Offers*.lean."""

tags = [
    "plain",
    "oldtotal",
    "reserve",
    "cap",
    "miss",
    "capLive",
    "child",
    "old",
    "forest",
    "kept",
    "mix",
    "twig",
    "tmix",
    "ttwig",
    "head",
    "prior",
    "tangent",
    "fhead",
    "later",
    "flater",
    "measured",
    "local",
    "last",
    "clocal",
    "clast",
    "yhead",
    "yprior",
    "ytangent",
    "yfhead",
    "ylater",
    "yflater",
]


def decode(t):
    co, t = t % 2**40, t >> 40
    tag, t = tags[t % 64], t >> 6
    args = [t >> (6 * i) & 63 for i in range(4)]
    m, q = (t >> 24) & 15, t >> 28
    a, b, c, d = args
    if tag in tags[:3]:
        s = tag
    elif tag in tags[3:7]:
        s = tag + str(a)
    elif tag in tags[7:10]:
        s = (
            [tag]
            + ([[i for i in range(4) if m & (1 << i)]] if tag == "kept" else [])
            + [v * 25000 for v in args]
        )
    elif tag in tags[10:14]:
        s = [tag, a, b, 1100000 + c * 50000, d * 25000]
    elif tag in tags[21:25]:
        s = [tag, a, q, d * 25000]
    elif tag.endswith("later"):
        s = [tag, a, b, d * 25000]
    else:
        s = [tag, a, d * 25000]
    return [s, co]


def encode(s, co):
    a = b = c = d = m = q = 0
    if type(s) == str:
        if s in tags[:3]:
            tag = s
        else:
            tag = s[:-1]
            a = int(s[-1])
    else:
        tag = s[0]
        if tag in tags[7:10]:
            a, b, c, d = [v // 25000 for v in s[-4:]]
            if tag == "kept":
                m = sum(1 << j for j in s[1])
        elif tag in tags[10:14]:
            a, b = s[1:3]
            c = (s[3] - 1100000) // 50000
            d = s[-1] // 25000
        else:
            a = s[1]
            d = s[-1] // 25000
            if tag in tags[21:25]:
                q = s[2]
            elif tag.endswith("later"):
                b = s[2]
    x = (
        co
        + (tags.index(tag) << 40)
        + (a << 46)
        + (b << 52)
        + (c << 58)
        + (d << 64)
        + (m << 70)
        + (q << 74)
    )
    assert 0 < x < 1 << 94 and decode(x) == [s, co], (s, co, x)
    return x


def pack(combo):
    assert 0 < len(combo) <= 16
    n = sum(encode(*c) << (96 * i) for i, c in enumerate(combo))
    assert [decode(n >> (96 * i) & (2**96 - 1)) for i in range(len(combo))] == combo
    return n
