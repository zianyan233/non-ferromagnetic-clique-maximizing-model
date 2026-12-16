#!/usr/bin/env python3
"""Integer-only replay of the three-spin witness. No external packages."""
from fractions import Fraction
from itertools import combinations, product
from math import comb, lcm

DEN = 2**24
NUM = ((DEN, 0, 0), (0, 1, 1), (0, 1, 0))


def partition(n, edges):
    num = 0
    for colors in product(range(3), repeat=n):
        w = 1
        for u, v in edges:
            w *= NUM[colors[u]][colors[v]]
            if not w:
                break
        num += w
    return Fraction(num, DEN**len(edges))


def components(n, edges):
    neighbors = [set() for _ in range(n)]
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    unseen = set(range(n))
    while unseen:
        root = unseen.pop()
        bag = {root}
        active = [root]
        while active:
            for v in neighbors[active.pop()] & unseen:
                unseen.remove(v)
                bag.add(v)
                active.append(v)
        yield bag


def clique_partition(k):
    return 1 + Fraction(k + 1, DEN**comb(k, 2))


def check(n, edges):
    direct = partition(n, edges)
    factored = Fraction(1)
    degrees = [0] * n
    cluster = True
    for u, v in edges:
        degrees[u] += 1
        degrees[v] += 1
    for component in components(n, edges):
        local = tuple((u, v) for u, v in edges if u in component)
        size, m = len(component), len(local)
        indep = sum(all(not ((bits >> u & 1) and (bits >> v & 1)) for u, v in local)
                    for bits in range(1 << n)
                    if all((bits >> u & 1) == 0 for u in range(n) if u not in component))
        z = 1 + Fraction(indep, DEN**m)
        factored *= z
        if m < comb(size, 2):
            cluster = False
            d = min(degrees[v] for v in component)
            k, e = d + 1, comb(d + 1, 2)
            assert 3 * size + 1 + 24 * e <= 24 * m
            gap = Fraction(4**size, DEN**m)
            assert z <= 1 + gap <= 1 + Fraction(1, 2*k * DEN**e)
            assert (1 + Fraction(1, 2*k * DEN**e))**k <= 1 + Fraction(1, DEN**e)
    assert direct == factored
    L = lcm(*(d + 1 for d in degrees))
    upper = Fraction(1)
    for d in degrees:
        upper *= clique_partition(d + 1)**(L // (d + 1))
    assert direct**L <= upper
    assert (direct**L == upper) == cluster


def main():
    a = (0, 1, -1)
    assert all(NUM[i][j] == NUM[j][i] >= 0 for i in range(3) for j in range(3))
    quadratic = Fraction(sum(a[i] * NUM[i][j] * a[j] for i in range(3) for j in range(3)), DEN)
    assert quadratic == Fraction(-1, DEN)
    print("Matrix: symmetric, entrywise nonnegative; quadratic form =", quadratic)
    for n in range(6):
        pairs = tuple(combinations(range(n), 2))
        assert partition(n, pairs) == (clique_partition(n) if n else 1)
        for mask in range(1 << len(pairs)):
            check(n, tuple(uv for i, uv in enumerate(pairs) if mask >> i & 1))
        print(f"n={n}: all {1 << len(pairs)} labeled graphs passed; equality exactly for unions of cliques")
    special = [
        ("star K1,7", 8, tuple((0, v) for v in range(1, 8))),
        ("biclique K4,4", 8, tuple((u, v) for u in range(4) for v in range(4, 8))),
        ("K8 minus one edge", 8, tuple(combinations(range(8), 2))[1:]),
        ("C8", 8, tuple((u, u + 1) for u in range(7)) + ((0, 7),)),
        ("K4 disjoint union P4", 8, tuple(combinations(range(4), 2)) + ((4, 5), (5, 6), (6, 7))),
    ]
    for label, n, edges in special:
        check(n, edges)
        print(label + ": exact comparison passed")
    print("Finite replay complete; the unbounded assertion is proved separately.")


if __name__ == "__main__":
    main()
