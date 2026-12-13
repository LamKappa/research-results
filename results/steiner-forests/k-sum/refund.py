"""Exact small check of the refund identity (2), not the approximation theorem."""

from itertools import combinations, product


def components(n, edges):
    labels = list(range(n))
    for x, y in edges:
        a, b = labels[x], labels[y]
        if a == b:
            return None
        labels = [a if value == b else value for value in labels]
    return labels


def check(n):
    vertices = range(n)
    edges = list(combinations(vertices, 2))
    count = 0
    for s in range(1, n):
        for old in combinations(edges, s):
            if components(n, old) is None:
                continue
            for size in range(2, n + 1):
                for labels in combinations(vertices, size):
                    new = [(labels[0], x) for x in labels[1:]][:s]
                    # Enumerate every feasible deletion set, independent of prices.
                    drops = []
                    for drop in combinations(range(s), len(new)):
                        kept = [e for i, e in enumerate(old) if i not in drop]
                        if components(n, kept + new) is not None:
                            drops.append(drop)
                    for w in product((0, 1, 3), repeat=s):
                        optimum = max(sum(w[i] for i in drop) for drop in drops)
                        integral = 0
                        for t in range(3):
                            light = [e for e, cost in zip(old, w) if cost <= t]
                            part = components(n, light)
                            rank = len({part[v] for v in labels}) - 1
                            integral += min(s - len(light), rank)
                        if optimum != integral:
                            raise AssertionError((old, labels, w, optimum, integral))
                        count += 1
    return count


if __name__ == "__main__":
    for n in range(2, 6):
        print(n, check(n))
