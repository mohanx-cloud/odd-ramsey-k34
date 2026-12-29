# K_{3,4}: finite neighborhood counting and leading constants

Source: Boyadzhiyska, Das, Lesgourgues and Petrova, [Odd-Ramsey numbers of complete bipartite graphs](https://arxiv.org/abs/2410.05887), Theorem 1.5, Proposition 4.1 and Lemma 4.2. The argument below uses their even-neighborhood method. This is a pencil-and-paper analysis, not a Lean-verified theorem; its improvement and novelty have not been independently reviewed.

## Correcting the starting constant

Theorem 1.5 itself gives `(1+o(1)) sqrt(n/8) = (1/sqrt(8)+o(1)) sqrt(n)`, not `(1/2+o(1)) sqrt(n)`. For fixed `t=4`, the paper's sharper Proposition 4.1 gives `(1/sqrt(2)+o(1)) sqrt(n)` (the minimum of `sqrt(n/2)` and `n/8` for large `n`). Thus 1/2 is a valid but weaker consequence of Proposition 4.1, not the displayed constant in Theorem 1.5.

## The paper's argument, specialized

Let `c` be a valid `r`-coloring of `K_n`, `m=n-1`, and for vertex `v` let `d_i(v)` be its degree in color `i`. Let `W(v)` count triples `S` disjoint from `v` for which at most one color has odd degree from `v` to `S`. For a triple, `W(v)` counts exactly the color patterns `aaa` and `aab`; three different colors would give three odd degrees.

1. For `v`, choose an ordered pair of neighbors joined to `v` in the same color. The number of choices is `P(v) = sum_i d_i(v)(d_i(v)-1)`. By averaging, `P(v) >= m(m-r)/r`; the exact integer lower bound is `P_min = r q(q-1)+2hq`, where `m=rq+h` and `0<=h<r`.
2. Choose a third neighbor in `n-3` ways. Each counted triple is represented at most `3! = 6` times, so `W(v) >= (n-3) P(v)/6`. Summing gives `|E| := sum_v W(v) >= n(n-3)P_min/6`. The paper weakens the available pair count further to `(n-3)(n-r-3)/r` for a uniform general-s bound. **Loss:** rounding in averaging, the uniform pair bound, and especially dividing every triple's multiplicity by 6. An `aab` triple has only 2 representations; an `aaa` triple has 6.
3. Fix a triple `S`. Every even-neighborhood vertex has a unique odd-degree color, since its total degree to `S` is 3. If at least `r+3` vertices have this property, their signature multiplicities contain two disjoint equal-color pairs: absent two such pairs, at most one color can have multiplicity 2 or 3 and all others have multiplicity at most 1. The four vertices in those pairs form an all-even `K_{3,4}`, contradicting validity. Hence `|E| <= min(r+2,n-3) binom(n,3)`. **Potential loss:** this bounds each triple independently and uses only the singleton parity signatures; it ignores compatibility between different triples and the global coloring. For `r>=2` and enough vertices the multiplicity bound is sharp as a standalone pigeonhole statement.
4. Combining the paper's displayed general-s estimate with `s=3,t=4` gives `n(n-3)^2(n-r-3)/(6r) <= (r+2) binom(n,3)` when the left-hand bound is applicable. Asymptotically `n <= (1+o(1))r(r+2)` when `r=o(n)`. Solving this quadratic directly gives `(1+o(1))sqrt(n)`. **Loss in the paper's convenient asymptotic corollary:** replacing the sum of two terms by twice their maximum gives the printed `sqrt(n/2)` bound. Theorem 1.5 makes a further uniform simplification to `sqrt(n/8)`.

There is no need to pass from `s=3` to `s'=4` in this proof. Such a passage would need a separate implication for the odd-color condition and is not assumed here.

## Exact count of triple patterns

For `0<=d<=m` define

```
g_m(d) = binom(d,2)(m-d) + binom(d,3).
```

At a vertex `v`, a triple with color pattern `aab` is counted exactly once by the first term for its repeated color, while an `aaa` triple is counted exactly once by the second term. Thus, without any approximation,

```
W(v) = sum_i g_m(d_i(v)).
```

The minimum over all nonnegative integer degrees summing to `m` occurs when the degrees differ by at most one. Indeed, for `0<=d<m`,

```
g_m(d+1)-g_m(d) = d(m-d-1).
```

If `a>=b+2` and `a+b<=m`, moving one unit from `a` to `b` changes the sum by

```
g_m(a-1)+g_m(b+1)-g_m(a)-g_m(b)
  = -(a-1-b)(m-a-b) <= 0.
```

Repeated balancing therefore reaches the balanced vector without increasing the sum. With `m=rq+h`, `0<=h<r`, every valid coloring must satisfy the exact finite necessary inequality

```
n [(r-h) g_m(q) + h g_m(q+1)]
    <= min(r+2,n-3) binom(n,3).                         (* )
```

This avoids the factor-3 loss in the paper's worst-case `3!` overcount for typical `aab` triples. Balancing is exact for an isolated degree vector; it does not assert that the balanced local vectors can all arise simultaneously in a valid edge coloring. The per-triple signature cap still discards global compatibility.

For `r` of order `sqrt(n)`, the left side of `(*)` is `(1+o(1)) n^4/(2r)` and the right side is `(1+o(1)) r n^3/6`. Consequently this calculation yields the **candidate bound**

```
r_odd(n,K_{3,4}) >= (sqrt(3)-o(1)) sqrt(n).
```

One can justify the asymptotic regime by splitting off `r >= n^(2/3)`, which already implies the conclusion, and using Theorem 1.5 to ensure `r -> infinity` in the remaining case. This derivation has not been formalized or independently refereed, and no novelty claim is made.

## Exact finite-n optimization

`constant_analysis.py` checks every integer `r` from 1 upward against the necessary inequality, with exact integer arithmetic; it reports the first `r` not ruled out. The pair column uses the exact balanced ordered-pair count but still divides by 6. The exact column uses `(*)`. Ratios are finite-n lower-bound coefficients, not fitted asymptotic constants.

| n | Pair bound | Pair / sqrt(n) | Exact bound | Exact / sqrt(n) |
|---:|---:|---:|---:|---:|
| 20 | 4 | 0.894427 | 6 | 1.341641 |
| 50 | 6 | 0.848528 | 10 | 1.414214 |
| 100 | 9 | 0.900000 | 15 | 1.500000 |
| 500 | 21 | 0.939149 | 36 | 1.609969 |
| 1000 | 31 | 0.980306 | 52 | 1.644384 |

The script checks the local triple formula against exhaustive three-color stars up to degree 8 and checks the balancing formula against an independent dynamic program through degree 20. Full output: `constant_analysis_results.txt`.

## Audit follow-up

See `ConstantAudit.md` for the factor-by-factor review, tests against the saved five-color witness and synthetic colorings, and the extension to fixed even t. The mathematical derivation has not been Lean-verified or independently refereed.
