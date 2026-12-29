import Spec
import Lemma

namespace OddRamsey

/-- Every odd-K₃,₄ valid coloring restricts to one on any initial segment. -/
theorem valid_restrict {m n r : Nat} (hmn : m ≤ n)
    (c : Fin n → Fin n → Fin r) (h : Valid c) :
    Valid (fun (u v : Fin m) => c (Fin.castLE hmn u) (Fin.castLE hmn v)) := by
  intro a b ha hb hab
  have inj : ∀ x y : Fin m, Fin.castLE hmn x = Fin.castLE hmn y → x = y := by
    intro x y eq
    apply Fin.ext
    have he := congrArg (fun z : Fin n => z.val) eq
    exact he
  have h' := h (fun i => Fin.castLE hmn (a i)) (fun j => Fin.castLE hmn (b j))
    (by intro i j eq; exact ha i j (inj _ _ eq))
    (by intro i j eq; exact hb i j (inj _ _ eq))
    (by intro i j eq; exact hab i j (inj _ _ eq))
  simpa [OddCopy, edgeColor, Fin.castLE] using h'

/-- No two-coloring of K_n is odd-K₃,₄ valid once n ≥ 7. -/
theorem no_valid_r2_of_seven (n : Nat) (hn : 7 ≤ n) :
    ¬ ∃ c : Fin n → Fin n → Fin 2, Valid c := by
  rintro ⟨c, hc⟩
  exact no_valid_k7_r2 _ (valid_restrict hn c hc)

#print axioms no_valid_r2_of_seven

end OddRamsey
