#!/usr/bin/env python3
"""Randomized search for odd-K_{3,4} colorings; failure is not a proof.

Each bit represents one copy. Per-color bitsets track which copies have an
odd number of edges of that color, so a recoloring updates exactly 2 bitsets.
"""
import argparse
import itertools
import json
import math
import random
from pathlib import Path


def incidence(n):
    edges = list(itertools.combinations(range(n), 2))
    index = {e: i for i, e in enumerate(edges)}
    count = math.comb(n, 3) * math.comb(n - 3, 4)
    masks = [bytearray((count + 7) // 8) for _ in edges]
    vertices = set(range(n))
    for k, (a, b) in enumerate(
        (a, b) for a in itertools.combinations(range(n), 3)
        for b in itertools.combinations(sorted(vertices.difference(a)), 4)
    ):
        for u in a:
            for v in b:
                masks[index[min(u, v), max(u, v)]][k // 8] |= 1 << (k % 8)
    return edges, [int.from_bytes(m, 'little') for m in masks], (1 << count) - 1, count


def violations(parity, full):
    covered = 0
    for bits in parity:
        covered |= bits
    return (full ^ covered).bit_count()


def search(n, r, edges, masks, full, rng, restarts, steps):
    best = math.inf
    for _ in range(restarts):
        colors = [rng.randrange(r) for _ in edges]
        parity = [0] * r
        for color, mask in zip(colors, masks):
            parity[color] ^= mask
        score = violations(parity, full)
        best = min(best, score)
        if score == 0:
            return 0, colors
        # Cooling permits occasional uphill moves to escape local minima.
        initial_temp = max(1.0, score / 20)
        for step in range(steps):
            e = rng.randrange(len(edges))
            old = colors[e]
            new = (old + rng.randrange(1, r)) % r
            parity[old] ^= masks[e]
            parity[new] ^= masks[e]
            candidate = violations(parity, full)
            temperature = max(0.1, initial_temp * (1 - step / steps))
            if candidate <= score or rng.random() < math.exp((score - candidate) / temperature):
                colors[e] = new
                score = candidate
                best = min(best, score)
                if score == 0:
                    return 0, colors
            else:
                parity[old] ^= masks[e]
                parity[new] ^= masks[e]
    return best, None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seed', type=int, default=20261229)
    parser.add_argument('--restarts', type=int, default=3)
    parser.add_argument('--steps', type=int, default=3000)
    args = parser.parse_args()
    if args.restarts < 1 or args.steps < 1:
        parser.error('restarts and steps must be positive')
    rng = random.Random(args.seed)
    print(f'seed={args.seed}, restarts={args.restarts}, steps={args.steps}', flush=True)
    for n in range(7, 15):
        edges, masks, full, copies = incidence(n)
        for r in (2, 3, 4):
            if r ** 3 >= n ** 2:
                print(f'n={n} r={r}: skipped (r^3 >= n^2)', flush=True)
                continue
            best, colors = search(n, r, edges, masks, full, rng, args.restarts, args.steps)
            print(f'n={n} r={r}: best violations={best} / {copies}; '
                  f'valid coloring {"FOUND" if colors is not None else "not found"}', flush=True)
            if colors is not None:
                result = {'n': n, 'r': r, 'seed': args.seed, 'violations': best,
                          'edges': [{'u': u, 'v': v, 'color': color}
                                    for (u, v), color in zip(edges, colors)]}
                path = Path(__file__).with_name('counterexample.json')
                path.write_text(json.dumps(result, indent=2) + '\n')
                print(f'Saved {path}', flush=True)
                return
    print('No valid coloring found in this search; this does not prove nonexistence.')


if __name__ == '__main__':
    main()
