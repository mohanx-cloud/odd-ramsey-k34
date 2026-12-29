import Lean

namespace OddRamsey

-- A coloring of unordered edges: the smaller endpoint is passed first.
def edgeColor {n r : Nat} (c : Fin n → Fin n → Fin r) (u v : Fin n) : Fin r :=
  if u.val ≤ v.val then c u v else c v u

-- a and b enumerate disjoint vertex classes of a copy of K_{3,4}.
def OddCopy {n r : Nat} (c : Fin n → Fin n → Fin r)
    (a : Fin 3 → Fin n) (b : Fin 4 → Fin n) : Prop :=
  ∃ k : Fin r,
    (((List.finRange 3).flatMap fun i =>
      (List.finRange 4).map fun j => edgeColor c (a i) (b j)).filter (· == k)).length % 2 = 1

def Valid {n r : Nat} (c : Fin n → Fin n → Fin r) : Prop :=
  ∀ (a : Fin 3 → Fin n) (b : Fin 4 → Fin n),
    (∀ i j, a i = a j → i = j) →
    (∀ i j, b i = b j → i = j) →
    (∀ i j, a i ≠ b j) → OddCopy c a b

-- Equivalent to r_odd(n,K_{3,4}) ≥ n^(2/3) eventually.
def MainConjecture : Prop :=
  ∃ N : Nat, ∀ n r : Nat, N ≤ n →
    ∀ c : Fin n → Fin n → Fin r, Valid c → n * n ≤ r * r * r

end OddRamsey
