#!/usr/bin/env python3
"""Exact degree-balancing consequences of the K_{3,4} neighborhood count."""
from math import comb, sqrt
from itertools import combinations, product


def triple_count(m, d):
    return (comb(d, 2) * (m - d) + comb(d, 3)) if d >= 3 else (m - d if d == 2 else 0)


def balanced_minimum(n, r):
    m = n - 1
    q, rem = divmod(m, r)
    return (r - rem) * triple_count(m, q) + rem * triple_count(m, q + 1)


def paper_pair_lower(n, r):
    m = n - 1
    q, rem = divmod(m, r)
    ordered_pairs = r * q * (q - 1) + 2 * rem * q
    return n * (n - 3) * ordered_pairs


def possible(n, r, exact=True):
    # An even triple-neighborhood of a vertex has a unique odd signature.
    # Avoiding two equal-signature pairs allows at most r+2 such vertices.
    max_neighborhoods = min(r + 2, n - 3) * comb(n, 3)
    if exact:
        return n * balanced_minimum(n, r) <= max_neighborhoods
    # Pair lower bound is divided by 6, without floating-point rounding.
    return paper_pair_lower(n, r) <= 6 * max_neighborhoods


def lower_bound(n, exact=True):
    # Only exclusions are claimed: all smaller r fail the necessary inequality.
    for r in range(1, n + 1):
        if possible(n, r, exact):
            return r
    raise AssertionError('no r in the search range satisfies the necessary inequality')


def self_test():
    # Check the closed count against explicit triples, then check balancing
    # against an independent dynamic program for small degree sequences.
    for m in range(1, 9):
        for colors in product(range(3), repeat=m):
            actual = sum(len({colors[i] for i in triple}) <= 2
                         for triple in combinations(range(m), 3))
            predicted = sum(triple_count(m, colors.count(c)) for c in range(3))
            assert actual == predicted, (m, colors, actual, predicted)
    for m in range(1, 21):
        for r in range(1, m + 2):
            dp = [0] + [10**9] * m
            for _ in range(r):
                dp = [min(dp[j-d] + triple_count(m, d) for d in range(j+1))
                      for j in range(m+1)]
            assert dp[m] == balanced_minimum(m+1, r), (m, r)
    print('Self-test: explicit star counts and degree-balancing DP passed.')


if __name__ == '__main__':
    self_test()
    print('n  pair_bound  pair/sqrt(n)  exact_bound  exact/sqrt(n)')
    for n in (20, 50, 100, 500, 1000):
        p, e = lower_bound(n, False), lower_bound(n, True)
        print(f'{n:4} {p:11} {p/sqrt(n):13.6f} {e:12} {e/sqrt(n):14.6f}')
    for n in (10000, 100000, 1000000):
        e = lower_bound(n, True)
        print(f'asymptotic check n={n}: bound={e}, ratio={e/sqrt(n):.6f}')
