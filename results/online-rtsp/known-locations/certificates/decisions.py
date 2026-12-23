"""Read the published Lean decision trees and the 96-bit action combinations.

Routes.lean describes a forest of binary split trees. An edge split changes
one of the four ordered mass vertices. A time split changes an interval.
A leaf declares which clock regimes and menus are required. Read the menus
from the associated Offers file in preorder and in the order of requests.
"""

import re
from fractions import Fraction as Q
from itertools import permutations

import formulas
from tables import fingerprint

from records import decode, pack


def unpack(word):
    w = word
    atoms = []
    while w:
        w, atom = divmod(w, 2**96)
        name, scale = decode(atom)
        assert 0 < scale <= 10**11
        atoms.append([name, scale])
    assert pack(atoms) == word
    return atoms


class Reader:
    def __init__(self, source):
        pattern = re.compile(r"tr\d+|\d+|true|false|\.[a-z]+|[,⟨⟩()]")
        assert not pattern.sub("", source).strip()
        self.words = iter(pattern.findall(source))

    def take(self, what=None):
        word = next(self.words)
        if what is not None and word != what:
            raise ValueError(f"expected {what}, got {word}")
        return word

    def number(self):
        return int(self.take())

    def end(self):
        assert next(self.words, None) is None


def menus(reader, band, part, mode, wide):
    """Read one gate. The optional child belongs to the second alternative."""
    reader.take("(")
    fork = reader.take()
    assert fork in (".plain", ".fork")
    result = []
    for branch in range(2 if fork == ".fork" else 1):
        reader.take("⟨")
        num = reader.number()
        reader.take(",")
        address = reader.number()
        reader.take("⟩")
        assert address == band["address"]
        band["address"] += 1
        height = mode + int(fork == ".fork" and branch == 0)
        assert 0 <= num <= height <= 4
        orders = sorted(
            order for j in range(num + 1) for order in permutations(range(num), j)
        )
        rows = [(order, unpack(next(part))) for order in orders]
        result.append(
            dict(
                k=num,
                num=address,
                h=height,
                child=mode if branch else -1,
                curve=wide,
                rows=rows,
            )
        )
    reader.take(")")
    return result


def nodes(reader, fragments, band, part, mode, span, edges, masses):
    head = reader.take()
    if head.startswith("tr"):
        sub = Reader(fragments.pop(head))
        yield from nodes(sub, fragments, band, part, mode, span, edges, masses)
        sub.end()
        return
    assert head == "("
    which = reader.take()
    a, b, d = span
    if which == ".time":
        for half in [(2 * a, a + b, 2 * d), (a + b, 2 * b, 2 * d)]:
            yield from nodes(reader, fragments, band, part, mode, half, edges, masses)
    elif which == ".edge":
        i, j = reader.number(), reader.number()
        assert 0 <= i < j < 4
        middle = tuple((x + y) / 2 for x, y in zip(masses[i], masses[j], strict=True))
        for left, right in ((i, j), (j, i)):
            updated = tuple(middle if t == left else p for t, p in enumerate(masses))
            yield from nodes(
                reader,
                fragments,
                band,
                part,
                mode,
                span,
                edges + ((left, right),),
                updated,
            )
    elif which == ".leaf":
        reader.take("⟨")
        label = reader.number()
        assert label == band["label"]
        band["label"] += 1
        basis = []
        for _ in range(3):
            reader.take(",")
            basis.append(reader.number())
        reader.take(",")
        boolean = reader.take()
        assert boolean in ("true", "false")
        wide = int(boolean == "true")
        reader.take(",")
        regimes = {".whole": (0,), ".slack": (1, 2), ".work": (3, 4, 2)}[reader.take()]
        sale = []
        for tag in regimes:
            offers = menus(reader, band, part, mode, wide)
            sale.append(
                dict(
                    label=label,
                    menus=offers,
                    w=mode,
                    tag=tag,
                    p=basis,
                    wide=wide,
                    X=(Q(a, 1000 * d), Q(b, 1000 * d)),
                    M=masses,
                    span=span,
                    expr=edges,
                    plateKey="m" + fingerprint((mode, edges)),
                    bodyKey="b" + fingerprint((span, tuple(basis), tag)),
                    rayKey="r" + str(tag),
                    start=band["start"],
                )
            )
        reader.take("⟩")
        yield sale
    else:
        raise ValueError(which)
    reader.take(")")


def load(folder):
    """Return bands, leaves and their clock regimes in the original order."""
    text = (folder / "Routes.lean").read_text(encoding="utf-8")
    data = re.findall(
        r"^def (tr\d+|band\d+) : (?:Tree|RootBand) := (.*?)\n\n", text, re.M | re.S
    )
    fragments = dict(data)
    assert len(fragments) == len(data) == 137
    band = {"address": 0, "label": 0}
    result = {}
    for mode in range(4):
        row = re.search(
            r"^def roots" + str(mode) + r" : List RootBand := \[(.*?)\]$", text, re.M
        )
        for name in row[1].split(", "):
            index = int(name.removeprefix("band"))
            assert index == len(result)
            band["start"] = band["address"]
            r = Reader(fragments.pop(name))
            r.take("⟨")
            a = r.number()
            r.take(",")
            b = r.number()
            r.take(",")
            raw = (folder / f"Offers{index}.lean").read_text(encoding="utf-8")
            part = (int(x, 16) for x in re.findall(r"0x[0-9a-f]+", raw))
            result[index] = list(
                nodes(
                    r, fragments, band, part, mode, (a, b, 1), (), formulas.covers(mode)
                )
            )
            r.take("⟩")
            r.end()
            assert next(part, None) is None
    assert (len(result), band["label"], band["address"], fragments) == (
        38,
        3622,
        6142,
        {},
    )
    return result
