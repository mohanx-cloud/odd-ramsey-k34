#!/usr/bin/env python3
"""Independent direct enumeration audit of the K_{3,4} neighborhood proof."""
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
import json
import random


def audit(n, r, color):
    vertices = range(n)
    triples = list(combinations(vertices, 3))
    pairs = [(u, v) for u in vertices for v in range(u + 1, n)]
    assert set(color) == set(pairs)
    def edge(u, v):
        return color[tuple(sorted((u, v)))]
    bad_copies = 0
    by_triple = {}
    total_direct = total_formula = total_pair_ordered = 0
    m = n - 1
    q, rem = divmod(m, r)
    pair_min = r * q * (q - 1) + 2 * rem * q
    g = lambda d: (comb(d, 2) * (m - d) if d >= 2 else 0) + (comb(d, 3) if d >= 3 else 0)
    balanced = (r - rem) * g(q) + rem * g(q + 1)
    for v in vertices:
        others = [u for u in vertices if u != v]
        degree = [sum(edge(v, u) == k for u in others) for k in range(r)]
        assert sum(degree) == m
        gsum = sum(g(d) for d in degree)
        pair_sum = sum(d * (d - 1) for d in degree)
        assert pair_sum >= pair_min
        assert r * pair_sum >= m * (m - r)
        direct = representation_count = 0
        for S in combinations(others, 3):
            counts = Counter(edge(v, u) for u in S)
            odd = [k for k, d in counts.items() if d % 2]
            is_even_neighborhood = len(odd) <= 1
            assert is_even_neighborhood == (len(counts) <= 2)
            if is_even_neighborhood:
                direct += 1
                assert len(odd) == 1
                representation_count += sum(d * (d - 1) for d in counts.values())
                by_triple.setdefault(S, []).append((v, odd[0]))
        assert direct == gsum and direct >= balanced
        assert representation_count == pair_sum * (n - 3)
        assert representation_count <= 6 * direct
        total_direct += direct
        total_formula += gsum
        total_pair_ordered += representation_count
    assert total_direct == total_formula and total_direct >= n * balanced
    assert 6 * total_direct >= n * (n - 3) * pair_min
    if n >= r + 3:
        assert 6 * r * total_direct >= n * (n - 3) ** 2 * (n - r - 3)
    max_signatures = 0
    for S in triples:
        outside = [v for v in vertices if v not in S]
        entries = by_triple.get(S, [])
        assert all(v not in S for v, _ in entries)
        max_signatures = max(max_signatures, len(entries))
        multiplicities = Counter(k for _, k in entries)
        pair_count = sum(k // 2 for k in multiplicities.values())
        # Verify the paper's pigeonhole bound, independently of validity.
        if pair_count <= 1:
            assert len(entries) <= r + 2
        if len(entries) >= r + 3:
            assert pair_count >= 2
        all_even_target = 0
        for T in combinations(outside, 4):
            cut_counts = Counter(edge(u, v) for u in S for v in T)
            bad = all(d % 2 == 0 for d in cut_counts.values())
            all_even_target += bad
            bad_copies += bad
        if pair_count >= 2:
            assert all_even_target > 0
    valid = bad_copies == 0
    if valid:
        assert all(len(by_triple.get(S, [])) <= min(r + 2, n - 3) for S in triples)
        upper = min(r + 2, n - 3) * comb(n, 3)
        assert total_direct <= upper
        assert n * balanced <= upper
    return {'n': n, 'r': r, 'valid': valid, 'even_K34': bad_copies,
            'neighborhoods': total_direct, 'balanced_lower': n * balanced,
            'pair_lower_scaled_by_6': n * (n - 3) * pair_min,
            'conditional_upper': min(r + 2, n - 3) * comb(n, 3),
            'max_neighborhoods_per_triple': max_signatures}


def main():
    data = json.loads(Path(__file__).with_name('k7_r5_witness.json').read_text())
    witness = {(e['u'], e['v']): e['color'] for e in data['edges']}
    print('saved witness:', audit(7, 5, witness))
    rng = random.Random(20261229)
    tested = valid_count = 0
    for n, r in ((7, 2), (7, 3), (7, 4), (7, 5), (8, 3), (8, 5), (10, 4), (10, 7)):
        pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
        for trial in range(40):
            colors = {e: rng.randrange(r) for e in pairs}
            result = audit(n, r, colors)
            tested += 1
            valid_count += result['valid']
            if trial == 0:
                print('synthetic example:', result)
    # Extreme unbalanced classes test that no balancing assumption is made.
    n, r = 9, 4
    mono = {(u, v): 0 for u in range(n) for v in range(u + 1, n)}
    print('monochromatic synthetic:', audit(n, r, mono))
    print(f'PASS: {tested} random synthetic colorings; valid among them: {valid_count}.')


if __name__ == '__main__':
    main()
