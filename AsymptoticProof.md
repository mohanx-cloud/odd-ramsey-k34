# Asymptotic consequence of the verified finite inequality

For a positive integer `n`, let `R(n) = r_odd(n, K_{3,4})` be the least number of colors in an edge-coloring of `K_n` for which every copy of `K_{3,4}` has a color occurring an odd number of times. Such a coloring exists: give every edge its own color (and use one color when there are no edges). We prove

\[
 R(n)\ge (\sqrt3-o(1))\sqrt n\qquad(n\to\infty).
\]

More precisely, for every `ε > 0` there is an `N` such that every valid coloring of `K_n` with `r` available colors satisfies `r ≥ (√3 − ε)√n` whenever `n ≥ N`. Unused colors are allowed. The argument below is a mathematical deduction from the kernel-checked finite theorem, not itself a Lean-checked proof.

## The finite inequality and two estimates

Write `m = n − 1`. For `r ≥ 1`, write `m = rq + h`, where `0 ≤ h < r`, and let `d_1, …, d_r` be the balanced list consisting of `r − h` copies of `q` and `h` copies of `q + 1`. Thus `Σ d_i = m`, every `d_i ≤ m`, and every `d_i ≤ m/r + 1`. All fractions below are real numbers. Put

\[
 g_m(d)=\binom d2(m-d)+\binom d3,\qquad
 B(n,r)=\sum_{i=1}^r g_m(d_i).
\]

The verified theorem says that any valid coloring satisfies

\[
 nB(n,r)\le (r+2)\binom n3. \tag{1}
\]

For integers `0 ≤ d ≤ m`, including `d = 0,1`, we have

\[
 g_m(d)=\frac{d(d-1)(3m-2d-2)}6.
\]

Since `d ≤ m`, this gives `g_m(d) ≥ d(d−1)(m−2)/6`. Also, by Cauchy–Schwarz,

\[
 \sum_i d_i(d_i-1)=\sum_i d_i^2-m\ge \frac{m^2}{r}-m. \tag{2}
\]

For `n ≥ 4` (so `m ≥ 3`), using these estimates in (1), and using `binom(n,3) = n m(m−1)/6`, yields

\[
 (m-2)\left(\frac mr-1\right)\le (r+2)(m-1). \tag{3}
\]

This remains true even if the expression in parentheses is negative. In particular, if `r` is bounded along any sequence with `n → ∞`, the left side of (3) grows quadratically in `m` while the right side grows only linearly, a contradiction. Hence **every sequence of valid colorings with `n → ∞` has `r → ∞`**. This conclusion follows directly from (1); no external asymptotic theorem is needed.

For the sharper estimate, suppose `1 ≤ r ≤ m` and `m − m/r − 1 ≥ 0`. Since each `d_i ≤ m/r + 1`, the nonnegative `binom(d_i,3)` term and (2) give

\[
 B(n,r)\ge \frac12\left(m-\frac mr-1\right)
       \left(\frac{m^2}{r}-m\right).
\]

The nonnegativity assumptions justify multiplying the lower bounds. Combining this with (1) and cancelling `n m/6 > 0` gives the explicit necessary inequality

\[
 3\left(m-\frac mr-1\right)\left(\frac mr-1\right)
 \le (r+2)(m-1). \tag{4}
\]

## Passing to the limit

Consider any sequence of valid colorings with `n → ∞`, with `r = r(n)` available colors. For `n > 0`, `r = 0` is impossible in the Lean model because a coloring is a function `Fin n → Fin n → Fin 0`; in the usual edge-coloring model, a complete graph having an edge cannot be colored with zero available colors. Thus eventually `r ≥ 1`.

Split the indices into two cases:

* If `r ≥ n^(2/3)`, then `r/√n ≥ n^(1/6) → ∞`. These indices satisfy every fixed lower bound of the required form eventually.
* If `r < n^(2/3)`, then `r/n → 0` uniformly along these indices. By (3), `r → ∞` along any infinite such subsequence. For all sufficiently large indices, `r ≤ m` and `m − m/r − 1 ≥ 0`, so (4) applies. Divide (4) by `m²/r > 0` to obtain

  \[
  3\left(1-\frac1r-\frac1m\right)
   \left(1-\frac rm\right)
  \le \frac{r(r+2)}m\left(1-\frac1m\right).
  \]

  The left side tends to `3`, and the final factor on the right tends to `1`. Consequently

  \[
  \liminf \frac{r(r+2)}m\ge 3.
  \]

  Since `r → ∞` and `m/n → 1`, this implies `liminf r²/n ≥ 3`, hence `liminf r/√n ≥ √3` on this subsequence.

If either case occurs only finitely often, it can simply be discarded. Thus the conclusion holds for every sequence of valid colorings. Equivalently, the quantified `ε` statement above holds: otherwise one could choose a counterexample for arbitrarily large `n` and obtain a contradicting sequence. Applying it to a minimum-color valid coloring gives the asserted bound on `R(n)`. Finite values of `n`, including `n < 4` and the vacuous-copy range `n < 7`, do not affect the eventual statement.

## Lean formalization

This deduction can be isolated in a new Lean file importing `Sqrt3Lower`, without editing `Sqrt3Lower.lean` or `Spec.lean`. The existing project has no external Lake dependencies and uses Lean core, so a direct formalization of real limits, square roots, and `o(1)` would require substantial additional infrastructure or adding a library such as Mathlib; it is not an immediate corollary available from the current imports. A practical core-only route is to formalize a quantified rational approximation or a polynomial finite consequence of (1), with eventual bounds stated using natural-number arithmetic, then separately connect it to the conventional real asymptotic notation. Either route needs proofs of the binomial identities, balanced-value estimates, and limit or explicit-threshold arithmetic. This file does not claim that those steps have already been formalized.
