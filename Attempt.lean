import Spec

namespace OddRamsey

-- A direct arithmetic attempt after exposing the coloring hypotheses.
-- The requested parity-combinatorial argument is the missing step.
theorem main_theorem : MainConjecture := by
  refine ⟨7, ?_⟩
  intro n r hn c hc
  omega

#print axioms main_theorem

end OddRamsey
