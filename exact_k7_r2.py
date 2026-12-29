#!/usr/bin/env python3
"""Exhaustively decide odd-K_{3,4} validity for two colors on K_7."""
from itertools import combinations
from pathlib import Path
import json

vertices = range(7)
edges = list(combinations(vertices, 2))
edge_index = {edge: i for i, edge in enumerate(edges)}
copies = []
for left in combinations(vertices, 3):
    right = tuple(v for v in vertices if v not in left)
    mask = sum(1 << edge_index[tuple(sorted((u, v)))] for u in left for v in right)
    copies.append(mask)

# The 12-edge target has even size: its two color-class counts have the
# same parity, so it is valid precisely when the count of color 1 is odd.
# Swapping both colors preserves validity and fixes the first edge to color 0.
assert len(edges) == 21 and len(copies) == 35
for assignment in range(1 << 20):
    coloring = assignment << 1
    if all((coloring & mask).bit_count() % 2 == 1 for mask in copies):
        # Independently count both classes for every copy before writing.
        for mask in copies:
            ones = sum((coloring >> e) & 1 for e in range(21) if mask >> e & 1)
            assert ones % 2 == 1 or (12 - ones) % 2 == 1
        witness = {'n': 7, 'r': 2, 'copies_checked': len(copies),
                   'edges': [{'u': u, 'v': v, 'color': (coloring >> i) & 1}
                             for i, (u, v) in enumerate(edges)]}
        path = Path(__file__).with_name('k7_r2_witness.json')
        path.write_text(json.dumps(witness, indent=2) + '\n')
        print(f'SAT: valid coloring found after {assignment + 1:,} assignments; saved {path}')
        break
else:
    print(f'UNSAT: exhaustively checked {1 << 20:,} colorings with edge {edges[0]} fixed to 0 (all 2^21 up to color swap).')
