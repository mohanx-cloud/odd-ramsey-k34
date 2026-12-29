# Audit of the K_{3,4} neighborhood bound

The analysis in `ConstantAnalysis.md` has been checked independently against direct enumeration in `audit_constant.py`. The derivation below is mathematical reasoning, not a Lean proof or an independent peer review. No claim of priority or novelty is made.

## Factor-by-factor check

* `d_i(v)` counts distinct vertices incident to `v` in color `i`, not edges between neighbors; their sum is exactly `m=n-1`.
* A 3-neighborhood has one odd color exactly when its three incident colors are `aaa` or `aab`. The `aaa` case contributes once to `sum_i binom(d_i,3)`; the `aab` case contributes once to `sum_i binom(d_i,2)(m-d_i)`. The third vertex in `aab` may have any color other than the repeated one. No assumption about balanced degrees or monochromatic stars is made.
* A repeated-color unordered pair has two orderings. There are `n-3` choices of a third vertex after a pair is selected. Thus `aaa` has six ordered representations and `aab` has two; the paper's universal division by six is a lower bound, not an identity.
* Degree balancing is an inequality applied separately at every vertex to its actual degree vector. For `a>=b+2`, the cost reduction is `(a-1-b)(m-a-b) >= 0` because the remaining nonnegative degrees sum to `m-a-b`. This applies even when some color classes are empty and even for extremely unbalanced degrees.
* For a fixed triple `S`, any vertex counted in `W` has exactly one odd color signature. Four such vertices with signatures in two equal-color pairs yield an even count in every color over all 12 crossing edges. If no two disjoint pairs exist, there are at most `r+2` vertices: each color contributes one baseline vertex, with at most two additional vertices in total. Restricting to distinct vertices outside `S` gives the additional cap `n-3`.
* Summing `W(v)` counts each `(v,S)` exactly once. Reversing the sum involves `binom(n,3)` choices of `S`, not `6 binom(n,3)`; the four-vertex construction uses two disjoint pairs, not two arbitrarily overlapping pairs.
* Thus every valid r-coloring satisfies `n B(n,r) <= min(r+2,n-3) binom(n,3)`, where `B` is the balanced exact local minimum. The proof does not assume the coloring is balanced. It lower-bounds the actual value by the minimum over all local degree vectors.
* Asymptotically, for `r -> infinity` and `r=o(n)`, `B(n,r) = (1+o(1))n^3/(2r)`, whereas the upper side is `(1+o(1)) r n^3/6` when `r -> infinity`. Therefore `r^2 >= (3-o(1))n`; the coefficient `sqrt(3)` comes from `1/2` versus `1/6`, not from an extra factor of 2, 3, or 4.

## Concrete tests

The saved `K_7`, five-color witness has no even `K_{3,4}`. Direct enumeration gives `sum_v W(v)=64`, the degree-balanced lower bound `7B=28`, and upper bound `min(7,4) binom(7,3)=140`; the pair-count inequality has `6 sum_v W(v)=384 >= 56`. Its degrees are not assumed balanced. The script also checks all triple-neighborhood formulas, representation counts, per-triple signature pigeonhole implications, and all K_{3,4} copies for 320 deterministic random colorings and one monochromatic coloring. It finds no violation. Invalid synthetic colorings are not incorrectly required to obey the upper bound, which is conditional on validity. Results are saved in `audit_constant_results.txt`.

These tests do not establish an asymptotic bound or prove the absence of mistakes. The balanced-minimum identity is separately checked by exhaustive local star enumeration and dynamic programming in `constant_analysis.py`.

## Generalization

For fixed even `t=2k`, the same triple-neighborhood count is unchanged. For any fixed triple, `k` disjoint equal-signature pairs would produce an even `K_{3,t}`. If there are at most `k-1` disjoint pairs, the number of counted vertices is at most `r+2(k-1)=r+t-2`; hence the same counting argument gives `(sqrt(3)-o(1))sqrt(n)` for each fixed even `t`, although other bounds may be stronger (notably when t=2 by swapping the bipartition sides).

For larger odd `s`, vertices in an even s-neighborhood still have a unique odd signature, and the upper bound `r+t-2` remains valid. The exact local count includes several multiplicity patterns rather than only `aaa` and `aab`. It can be expressed as the coefficient of `z^s` in `sum_i O_i(z) product_{j!=i} E_j(z)`, where `E_i=((1+z)^d_i+(1-z)^d_i)/2` and `O_i=((1+z)^d_i-(1-z)^d_i)/2`. The simple one-variable balancing calculation used for s=3 does not automatically establish the optimum in these multivariate counts, so no larger-s constant is claimed.
