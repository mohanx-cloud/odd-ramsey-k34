#!/usr/bin/env python3
"""Search zero-sum F_2^3 vertex signatures avoiding zero triple sums.

For n=7 this is the spanning K_{3,4} parity condition. For n=8 it is
only an abstract triple condition, not the non-spanning K_{3,4} condition.
"""
from functools import reduce
from itertools import combinations, product
from operator import xor

for n in (7, 8):
    triples = tuple(combinations(range(n), 3))
    tested = 0
    for prefix in product(range(8), repeat=n - 1):
        signatures = prefix + (reduce(xor, prefix, 0),)
        tested += 1
        if all(signatures[a] ^ signatures[b] ^ signatures[c] for a, b, c in triples):
            print(f'n={n}: SAT after {tested} zero-sum signatures; witness={signatures}')
            break
    else:
        print(f'n={n}: UNSAT after {tested} zero-sum signatures')
