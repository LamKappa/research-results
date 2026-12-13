"""Small exact check of the two-way step of F2. Vertex zero is the root."""

from functools import lru_cache
from itertools import combinations


def forest(edges):
    parent = {}

    def root(v):
        while v in parent:
            v = parent[v]
        return v

    for u, v in edges:
        a, b = root(u), root(v)
        if a == b:
            return False
        parent[a] = b
    return True


def partitions(edges):
    if not edges:
        yield ()
        return
    e, *rest = edges
    for blocks in partitions(rest):
        yield ((e,),) + blocks
        for i in range(len(blocks)):
            yield blocks[:i] + ((e,) + blocks[i],) + blocks[i + 1 :]


def vertices(edges):
    return {v for e in edges for v in e}


@lru_cache(None)
def exchanges(x, y, insert):
    """Valid old deletions for this insertion, ignoring colors."""
    result = []
    for drop in combinations(x, len(insert)):
        if forest(tuple(e for e in x if e not in drop) + insert) and forest(
            tuple(e for e in y if e not in insert) + drop
        ):
            result.append(frozenset(drop))
    return result


def check(n):
    # Each tree is simple. Equal endpoint pairs across trees retain separate IDs.
    trees = [t for t in combinations(combinations(range(n), 2), n - 1) if forest(t)]
    if len(trees) != n ** (n - 2):
        raise AssertionError("tree enumeration")
    by_count = [[] for _ in range(n)]
    for x in trees:
        red_options = [e for e in x if 0 in e]
        for b in range(len(red_options) + 1):
            for red in combinations(red_options, b):
                by_count[b].append((x, frozenset(red)))
    count = 0
    for colored in by_count:
        for y, red_y in colored:
            for blocks in partitions(y):
                if any(
                    len(vertices(c)) != len(c) + 1 or len(red_y.intersection(c)) > 1
                    for c in blocks
                ):
                    continue
                p = max(map(len, blocks))
                choices = []
                for size in range(1, min(p + 1, len(blocks)) + 1):
                    for group in combinations(blocks, size):
                        insert = tuple(sorted(sum(group, ())))
                        choices.append((insert, len(red_y.intersection(insert))))
                for x, red_x in colored:
                    if not any(
                        len(red_x & drop) == r
                        for insert, r in choices
                        for drop in exchanges(x, y, insert)
                    ):
                        raise AssertionError((x, red_x, y, red_y, blocks))
                    count += 1
    exchanges.cache_clear()
    return count


if __name__ == "__main__":
    for n in range(2, 6):
        print(n, check(n))
