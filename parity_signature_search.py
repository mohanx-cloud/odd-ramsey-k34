#!/usr/bin/env python3
"""Exact linear-parity test for K_7, K_{3,4}, and three colors."""
from itertools import combinations, product
from functools import reduce
from operator import xor

triples = list(combinations(range(7), 3))
# Two coordinates suffice: every 12-edge cut has total color parity zero.
assignments = [v + (reduce(xor, v, 0),) for v in product(range(4), repeat=6)]
zero_on = [sum(1 << i for i, v in enumerate(assignments)
               if reduce(xor, (v[j] for j in tri), 0) == 0) for tri in triples]
uncovered = (1 << len(assignments)) - 1
chosen = []
while uncovered:
    k = max(range(len(triples)), key=lambda i: (zero_on[i] & uncovered).bit_count())
    chosen.append(k)
    uncovered &= ~zero_on[k]
# Delete redundant cuts, retaining an exactly checked certificate.
for k in chosen[:]:
    others = [j for j in chosen if j != k]
    if reduce(int.__or__, (zero_on[j] for j in others), 0).bit_count() == len(assignments):
        chosen.remove(k)
print('Checked', len(assignments), 'zero-sum assignments of vertex signatures in F_2^2.')
print('UNSAT: every assignment makes at least one listed cut parity vector zero.')
print('Cuts:', [triples[i] for i in chosen], '(count:', len(chosen), ')')
assert all(any(reduce(xor, (v[j] for j in triples[i]), 0) == 0 for i in chosen)
           for v in assignments)
