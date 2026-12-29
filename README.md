# Odd-Ramsey bounds for K₃,₄

This standalone Lean 4 project studies edge colorings of complete graphs in which every copy of K₃,₄ has a color appearing on an odd number of its edges. The definitions of the coloring and validity condition are in [`Spec.lean`](Spec.lean).

## Kernel-checked results

- [`UpperK7R5.lean`](UpperK7R5.lean) defines an explicit five-coloring of K₇ and proves `OddRamsey.exists_valid_k7_r5`: there exists a valid coloring of K₇ with five colors.
- [`Sqrt3Lower.lean`](Sqrt3Lower.lean) proves `OddRamsey.Sqrt3.finite_lower_bound`: every valid coloring of Kₙ with `r` colors satisfies

  ```text
  n * B(n, r) ≤ (r + 2) * choose(n, 3),
  ```

  where `choose` is the Pascal-recursive binomial coefficient in the file. With `m = n - 1`, `q = m / r`, and `h = m % r` using Lean's natural-number division and remainder, the exact balanced value is

  ```text
  g(m, d) = choose(d, 2) * (m - d) + choose(d, 3)
  B(n, r) = (r - h) * g(m, q) + h * g(m, q + 1).
  ```

  The theorem is stated for all natural numbers `n` and `r` and assumes `Valid c`. It verifies the finite inequality; the deduction of an asymptotic constant and any novelty claim require separate work. See [`ConstantAnalysis.md`](ConstantAnalysis.md) and [`ConstantAudit.md`](ConstantAudit.md) for the existing, non-formal asymptotic discussion and audit.

For these two theorems, `#print axioms` reports exactly:

```text
'OddRamsey.exists_valid_k7_r5' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddRamsey.Sqrt3.finite_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Build and check

Install Lean through [elan](https://github.com/leanprover/elan). The project pins Lean 4.19.0 in `lean-toolchain` and has no external Lake dependencies. From this directory run:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
```

To check the axiom dependencies directly after building, run:

```sh
printf 'import UpperK7R5\nimport Sqrt3Lower\n#print axioms OddRamsey.exists_valid_k7_r5\n#print axioms OddRamsey.Sqrt3.finite_lower_bound\n' > /tmp/odd-ramsey-axioms.lean
lake env lean /tmp/odd-ramsey-axioms.lean
```

The source files include earlier experiments, search scripts, traces, and build logs. The `main` branch and `v0.1-finite-verified` tag record the finite verified baseline; `paper-expansion` is for subsequent work on the asymptotic deduction, literature review, and manuscript.
