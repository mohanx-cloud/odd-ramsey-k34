import Spec

namespace OddRamsey

/-- A parity-signature assignment on seven vertices in F₂³. -/
def fifteenCutCounterexample (i : Fin 7) : BitVec 3 :=
  if i.val < 4 then 1 else if i.val = 4 then 3 else if i.val = 5 then 5 else 6

/-- The signatures satisfy the necessary handshake condition. -/
theorem fifteen_cut_signature_sum :
    fifteenCutCounterexample 0 ^^^ fifteenCutCounterexample 1 ^^^
    fifteenCutCounterexample 2 ^^^ fifteenCutCounterexample 3 ^^^
    fifteenCutCounterexample 4 ^^^ fifteenCutCounterexample 5 ^^^
    fifteenCutCounterexample 6 = 0 := by decide

/-- Every triple containing vertex 0 has nonzero parity. -/
theorem fifteen_cuts_all_nonzero :
    ∀ i j : Fin 7, i ≠ 0 → j ≠ 0 → i ≠ j →
      fifteenCutCounterexample 0 ^^^ fifteenCutCounterexample i ^^^
      fifteenCutCounterexample j ≠ 0 := by decide

/-- A different triple detects this assignment, so this is not a coloring witness. -/
theorem other_cut_zero :
    fifteenCutCounterexample 4 ^^^ fifteenCutCounterexample 5 ^^^
    fifteenCutCounterexample 6 = 0 := by decide

#print axioms fifteen_cut_signature_sum
#print axioms fifteen_cuts_all_nonzero
#print axioms other_cut_zero

end OddRamsey
