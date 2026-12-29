import Spec
import Std.Tactic.BVDecide

namespace OddRamsey

private def leftPart : Fin 3 → Fin 7 := fun i => ⟨i.val, by omega⟩
private def rightPart : Fin 4 → Fin 7 := fun i => ⟨i.val + 3, by omega⟩

/-- A monochromatic K₇ cannot be odd-K₃,₄ valid, for either color. -/
theorem no_monochromatic_valid (k : Fin 2) :
    ¬ Valid (fun (_ _ : Fin 7) => k) := by
  intro h
  have odd := h leftPart rightPart (by intro i j h; apply Fin.ext; simpa [leftPart] using congrArg Fin.val h)
    (by intro i j h; apply Fin.ext; simp [rightPart] at h; omega)
    (by intro i j h; have := congrArg Fin.val h; simp [leftPart, rightPart] at this; omega)
  rcases odd with ⟨color, odd⟩
  simp [edgeColor, List.finRange] at odd
  by_cases he : k = color <;> simp [he] at odd

#print axioms no_monochromatic_valid


-- Bit positions enumerate unordered pairs lexicographically.
def isValidK7R2 (c : BitVec 21) : Bool :=
  (c.getLsbD 2 ^^ c.getLsbD 3 ^^ c.getLsbD 4 ^^ c.getLsbD 5 ^^ c.getLsbD 7 ^^ c.getLsbD 8 ^^ c.getLsbD 9 ^^ c.getLsbD 10 ^^ c.getLsbD 11 ^^ c.getLsbD 12 ^^ c.getLsbD 13 ^^ c.getLsbD 14)
  && (c.getLsbD 1 ^^ c.getLsbD 3 ^^ c.getLsbD 4 ^^ c.getLsbD 5 ^^ c.getLsbD 6 ^^ c.getLsbD 8 ^^ c.getLsbD 9 ^^ c.getLsbD 10 ^^ c.getLsbD 11 ^^ c.getLsbD 15 ^^ c.getLsbD 16 ^^ c.getLsbD 17)
  && (c.getLsbD 1 ^^ c.getLsbD 2 ^^ c.getLsbD 4 ^^ c.getLsbD 5 ^^ c.getLsbD 6 ^^ c.getLsbD 7 ^^ c.getLsbD 9 ^^ c.getLsbD 10 ^^ c.getLsbD 12 ^^ c.getLsbD 15 ^^ c.getLsbD 18 ^^ c.getLsbD 19)
  && (c.getLsbD 1 ^^ c.getLsbD 2 ^^ c.getLsbD 3 ^^ c.getLsbD 5 ^^ c.getLsbD 6 ^^ c.getLsbD 7 ^^ c.getLsbD 8 ^^ c.getLsbD 10 ^^ c.getLsbD 13 ^^ c.getLsbD 16 ^^ c.getLsbD 18 ^^ c.getLsbD 20)
  && (c.getLsbD 1 ^^ c.getLsbD 2 ^^ c.getLsbD 3 ^^ c.getLsbD 4 ^^ c.getLsbD 6 ^^ c.getLsbD 7 ^^ c.getLsbD 8 ^^ c.getLsbD 9 ^^ c.getLsbD 14 ^^ c.getLsbD 17 ^^ c.getLsbD 19 ^^ c.getLsbD 20)
  && (c.getLsbD 0 ^^ c.getLsbD 3 ^^ c.getLsbD 4 ^^ c.getLsbD 5 ^^ c.getLsbD 6 ^^ c.getLsbD 12 ^^ c.getLsbD 13 ^^ c.getLsbD 14 ^^ c.getLsbD 7 ^^ c.getLsbD 15 ^^ c.getLsbD 16 ^^ c.getLsbD 17)
  && (c.getLsbD 0 ^^ c.getLsbD 2 ^^ c.getLsbD 4 ^^ c.getLsbD 5 ^^ c.getLsbD 6 ^^ c.getLsbD 11 ^^ c.getLsbD 13 ^^ c.getLsbD 14 ^^ c.getLsbD 8 ^^ c.getLsbD 15 ^^ c.getLsbD 18 ^^ c.getLsbD 19)
  && (c.getLsbD 0 ^^ c.getLsbD 2 ^^ c.getLsbD 3 ^^ c.getLsbD 5 ^^ c.getLsbD 6 ^^ c.getLsbD 11 ^^ c.getLsbD 12 ^^ c.getLsbD 14 ^^ c.getLsbD 9 ^^ c.getLsbD 16 ^^ c.getLsbD 18 ^^ c.getLsbD 20)
  && (c.getLsbD 0 ^^ c.getLsbD 2 ^^ c.getLsbD 3 ^^ c.getLsbD 4 ^^ c.getLsbD 6 ^^ c.getLsbD 11 ^^ c.getLsbD 12 ^^ c.getLsbD 13 ^^ c.getLsbD 10 ^^ c.getLsbD 17 ^^ c.getLsbD 19 ^^ c.getLsbD 20)
  && (c.getLsbD 0 ^^ c.getLsbD 1 ^^ c.getLsbD 4 ^^ c.getLsbD 5 ^^ c.getLsbD 7 ^^ c.getLsbD 11 ^^ c.getLsbD 16 ^^ c.getLsbD 17 ^^ c.getLsbD 8 ^^ c.getLsbD 12 ^^ c.getLsbD 18 ^^ c.getLsbD 19)
  && (c.getLsbD 0 ^^ c.getLsbD 1 ^^ c.getLsbD 3 ^^ c.getLsbD 5 ^^ c.getLsbD 7 ^^ c.getLsbD 11 ^^ c.getLsbD 15 ^^ c.getLsbD 17 ^^ c.getLsbD 9 ^^ c.getLsbD 13 ^^ c.getLsbD 18 ^^ c.getLsbD 20)
  && (c.getLsbD 0 ^^ c.getLsbD 1 ^^ c.getLsbD 3 ^^ c.getLsbD 4 ^^ c.getLsbD 7 ^^ c.getLsbD 11 ^^ c.getLsbD 15 ^^ c.getLsbD 16 ^^ c.getLsbD 10 ^^ c.getLsbD 14 ^^ c.getLsbD 19 ^^ c.getLsbD 20)
  && (c.getLsbD 0 ^^ c.getLsbD 1 ^^ c.getLsbD 2 ^^ c.getLsbD 5 ^^ c.getLsbD 8 ^^ c.getLsbD 12 ^^ c.getLsbD 15 ^^ c.getLsbD 19 ^^ c.getLsbD 9 ^^ c.getLsbD 13 ^^ c.getLsbD 16 ^^ c.getLsbD 20)
  && (c.getLsbD 0 ^^ c.getLsbD 1 ^^ c.getLsbD 2 ^^ c.getLsbD 4 ^^ c.getLsbD 8 ^^ c.getLsbD 12 ^^ c.getLsbD 15 ^^ c.getLsbD 18 ^^ c.getLsbD 10 ^^ c.getLsbD 14 ^^ c.getLsbD 17 ^^ c.getLsbD 20)
  && (c.getLsbD 0 ^^ c.getLsbD 1 ^^ c.getLsbD 2 ^^ c.getLsbD 3 ^^ c.getLsbD 9 ^^ c.getLsbD 13 ^^ c.getLsbD 16 ^^ c.getLsbD 18 ^^ c.getLsbD 10 ^^ c.getLsbD 14 ^^ c.getLsbD 17 ^^ c.getLsbD 19)
  && (c.getLsbD 0 ^^ c.getLsbD 8 ^^ c.getLsbD 9 ^^ c.getLsbD 10 ^^ c.getLsbD 1 ^^ c.getLsbD 12 ^^ c.getLsbD 13 ^^ c.getLsbD 14 ^^ c.getLsbD 2 ^^ c.getLsbD 15 ^^ c.getLsbD 16 ^^ c.getLsbD 17)
  && (c.getLsbD 0 ^^ c.getLsbD 7 ^^ c.getLsbD 9 ^^ c.getLsbD 10 ^^ c.getLsbD 1 ^^ c.getLsbD 11 ^^ c.getLsbD 13 ^^ c.getLsbD 14 ^^ c.getLsbD 3 ^^ c.getLsbD 15 ^^ c.getLsbD 18 ^^ c.getLsbD 19)
  && (c.getLsbD 0 ^^ c.getLsbD 7 ^^ c.getLsbD 8 ^^ c.getLsbD 10 ^^ c.getLsbD 1 ^^ c.getLsbD 11 ^^ c.getLsbD 12 ^^ c.getLsbD 14 ^^ c.getLsbD 4 ^^ c.getLsbD 16 ^^ c.getLsbD 18 ^^ c.getLsbD 20)
  && (c.getLsbD 0 ^^ c.getLsbD 7 ^^ c.getLsbD 8 ^^ c.getLsbD 9 ^^ c.getLsbD 1 ^^ c.getLsbD 11 ^^ c.getLsbD 12 ^^ c.getLsbD 13 ^^ c.getLsbD 5 ^^ c.getLsbD 17 ^^ c.getLsbD 19 ^^ c.getLsbD 20)
  && (c.getLsbD 0 ^^ c.getLsbD 6 ^^ c.getLsbD 9 ^^ c.getLsbD 10 ^^ c.getLsbD 2 ^^ c.getLsbD 11 ^^ c.getLsbD 16 ^^ c.getLsbD 17 ^^ c.getLsbD 3 ^^ c.getLsbD 12 ^^ c.getLsbD 18 ^^ c.getLsbD 19)
  && (c.getLsbD 0 ^^ c.getLsbD 6 ^^ c.getLsbD 8 ^^ c.getLsbD 10 ^^ c.getLsbD 2 ^^ c.getLsbD 11 ^^ c.getLsbD 15 ^^ c.getLsbD 17 ^^ c.getLsbD 4 ^^ c.getLsbD 13 ^^ c.getLsbD 18 ^^ c.getLsbD 20)
  && (c.getLsbD 0 ^^ c.getLsbD 6 ^^ c.getLsbD 8 ^^ c.getLsbD 9 ^^ c.getLsbD 2 ^^ c.getLsbD 11 ^^ c.getLsbD 15 ^^ c.getLsbD 16 ^^ c.getLsbD 5 ^^ c.getLsbD 14 ^^ c.getLsbD 19 ^^ c.getLsbD 20)
  && (c.getLsbD 0 ^^ c.getLsbD 6 ^^ c.getLsbD 7 ^^ c.getLsbD 10 ^^ c.getLsbD 3 ^^ c.getLsbD 12 ^^ c.getLsbD 15 ^^ c.getLsbD 19 ^^ c.getLsbD 4 ^^ c.getLsbD 13 ^^ c.getLsbD 16 ^^ c.getLsbD 20)
  && (c.getLsbD 0 ^^ c.getLsbD 6 ^^ c.getLsbD 7 ^^ c.getLsbD 9 ^^ c.getLsbD 3 ^^ c.getLsbD 12 ^^ c.getLsbD 15 ^^ c.getLsbD 18 ^^ c.getLsbD 5 ^^ c.getLsbD 14 ^^ c.getLsbD 17 ^^ c.getLsbD 20)
  && (c.getLsbD 0 ^^ c.getLsbD 6 ^^ c.getLsbD 7 ^^ c.getLsbD 8 ^^ c.getLsbD 4 ^^ c.getLsbD 13 ^^ c.getLsbD 16 ^^ c.getLsbD 18 ^^ c.getLsbD 5 ^^ c.getLsbD 14 ^^ c.getLsbD 17 ^^ c.getLsbD 19)
  && (c.getLsbD 1 ^^ c.getLsbD 6 ^^ c.getLsbD 13 ^^ c.getLsbD 14 ^^ c.getLsbD 2 ^^ c.getLsbD 7 ^^ c.getLsbD 16 ^^ c.getLsbD 17 ^^ c.getLsbD 3 ^^ c.getLsbD 8 ^^ c.getLsbD 18 ^^ c.getLsbD 19)
  && (c.getLsbD 1 ^^ c.getLsbD 6 ^^ c.getLsbD 12 ^^ c.getLsbD 14 ^^ c.getLsbD 2 ^^ c.getLsbD 7 ^^ c.getLsbD 15 ^^ c.getLsbD 17 ^^ c.getLsbD 4 ^^ c.getLsbD 9 ^^ c.getLsbD 18 ^^ c.getLsbD 20)
  && (c.getLsbD 1 ^^ c.getLsbD 6 ^^ c.getLsbD 12 ^^ c.getLsbD 13 ^^ c.getLsbD 2 ^^ c.getLsbD 7 ^^ c.getLsbD 15 ^^ c.getLsbD 16 ^^ c.getLsbD 5 ^^ c.getLsbD 10 ^^ c.getLsbD 19 ^^ c.getLsbD 20)
  && (c.getLsbD 1 ^^ c.getLsbD 6 ^^ c.getLsbD 11 ^^ c.getLsbD 14 ^^ c.getLsbD 3 ^^ c.getLsbD 8 ^^ c.getLsbD 15 ^^ c.getLsbD 19 ^^ c.getLsbD 4 ^^ c.getLsbD 9 ^^ c.getLsbD 16 ^^ c.getLsbD 20)
  && (c.getLsbD 1 ^^ c.getLsbD 6 ^^ c.getLsbD 11 ^^ c.getLsbD 13 ^^ c.getLsbD 3 ^^ c.getLsbD 8 ^^ c.getLsbD 15 ^^ c.getLsbD 18 ^^ c.getLsbD 5 ^^ c.getLsbD 10 ^^ c.getLsbD 17 ^^ c.getLsbD 20)
  && (c.getLsbD 1 ^^ c.getLsbD 6 ^^ c.getLsbD 11 ^^ c.getLsbD 12 ^^ c.getLsbD 4 ^^ c.getLsbD 9 ^^ c.getLsbD 16 ^^ c.getLsbD 18 ^^ c.getLsbD 5 ^^ c.getLsbD 10 ^^ c.getLsbD 17 ^^ c.getLsbD 19)
  && (c.getLsbD 2 ^^ c.getLsbD 7 ^^ c.getLsbD 11 ^^ c.getLsbD 17 ^^ c.getLsbD 3 ^^ c.getLsbD 8 ^^ c.getLsbD 12 ^^ c.getLsbD 19 ^^ c.getLsbD 4 ^^ c.getLsbD 9 ^^ c.getLsbD 13 ^^ c.getLsbD 20)
  && (c.getLsbD 2 ^^ c.getLsbD 7 ^^ c.getLsbD 11 ^^ c.getLsbD 16 ^^ c.getLsbD 3 ^^ c.getLsbD 8 ^^ c.getLsbD 12 ^^ c.getLsbD 18 ^^ c.getLsbD 5 ^^ c.getLsbD 10 ^^ c.getLsbD 14 ^^ c.getLsbD 20)
  && (c.getLsbD 2 ^^ c.getLsbD 7 ^^ c.getLsbD 11 ^^ c.getLsbD 15 ^^ c.getLsbD 4 ^^ c.getLsbD 9 ^^ c.getLsbD 13 ^^ c.getLsbD 18 ^^ c.getLsbD 5 ^^ c.getLsbD 10 ^^ c.getLsbD 14 ^^ c.getLsbD 19)
  && (c.getLsbD 3 ^^ c.getLsbD 8 ^^ c.getLsbD 12 ^^ c.getLsbD 15 ^^ c.getLsbD 4 ^^ c.getLsbD 9 ^^ c.getLsbD 13 ^^ c.getLsbD 16 ^^ c.getLsbD 5 ^^ c.getLsbD 10 ^^ c.getLsbD 14 ^^ c.getLsbD 17)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem no_valid_k7_r2_bv (c : BitVec 21) : isValidK7R2 c = false := by
  simp only [isValidK7R2]
  bv_decide

#print axioms no_valid_k7_r2_bv


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem odd12 : ∀ (a b c d e f g h i j k l col : Fin 2),
  (([a,b,c,d,e,f,g,h,i,j,k,l].filter (· == col)).length % 2 = 1) →
  ((a == 1) ^^ (b == 1) ^^ (c == 1) ^^ (d == 1) ^^ (e == 1) ^^ (f == 1) ^^ (g == 1) ^^ (h == 1) ^^ (i == 1) ^^ (j == 1) ^^ (k == 1) ^^ (l == 1)) = true := by
  decide

private def a0 : Fin 3 → Fin 7 := (fun i => if i = 0 then 0 else if i = 1 then 1 else 2)
private def b0 : Fin 4 → Fin 7 := (fun i => if i = 0 then 3 else if i = 1 then 4 else if i = 2 then 5 else 6)
private def a9 : Fin 3 → Fin 7 := (fun i => if i = 0 then 0 else if i = 1 then 3 else 4)
private def b9 : Fin 4 → Fin 7 := (fun i => if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 5 else 6)
private def a14 : Fin 3 → Fin 7 := (fun i => if i = 0 then 0 else if i = 1 then 5 else 6)
private def b14 : Fin 4 → Fin 7 := (fun i => if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 3 else 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no_valid_k7_r2 (c : Fin 7 → Fin 7 → Fin 2) : ¬ Valid c := by
  intro h
  have h0 := h a0 b0 (by decide) (by decide) (by decide)
  obtain ⟨col0, h0⟩ := h0
  simp [a0, b0, edgeColor, List.finRange] at h0
  have p0 := odd12 _ _ _ _ _ _ _ _ _ _ _ _ col0 h0
  have h9 := h a9 b9 (by decide) (by decide) (by decide)
  obtain ⟨col9, h9⟩ := h9
  simp [a9, b9, edgeColor, List.finRange] at h9
  have p9 := odd12 _ _ _ _ _ _ _ _ _ _ _ _ col9 h9
  have h14 := h a14 b14 (by decide) (by decide) (by decide)
  obtain ⟨col14, h14⟩ := h14
  simp [a14, b14, edgeColor, List.finRange] at h14
  have p14 := odd12 _ _ _ _ _ _ _ _ _ _ _ _ col14 h14
  simp (config := {decide := true}) at p0 p9 p14
  bv_decide

#print axioms no_valid_k7_r2

-- The list uses the same lexicographic edge order as isValidK7R2.
def encodeK7R2 (c : Fin 7 → Fin 7 → Fin 2) : BitVec 21 :=
  BitVec.ofBoolListLE [(c 0 1 == 1), (c 0 2 == 1), (c 0 3 == 1), (c 0 4 == 1), (c 0 5 == 1), (c 0 6 == 1), (c 1 2 == 1), (c 1 3 == 1), (c 1 4 == 1), (c 1 5 == 1), (c 1 6 == 1), (c 2 3 == 1), (c 2 4 == 1), (c 2 5 == 1), (c 2 6 == 1), (c 3 4 == 1), (c 3 5 == 1), (c 3 6 == 1), (c 4 5 == 1), (c 4 6 == 1), (c 5 6 == 1)]

-- This implication follows from the independently proved impossibility above;
-- it is not a direct verification of the encoding's bit correspondence.
theorem valid_implies_encoded_valid (c : Fin 7 → Fin 7 → Fin 2)
    (h : Valid c) : isValidK7R2 (encodeK7R2 c) = true := by
  exact False.elim (no_valid_k7_r2 c h)

#print axioms valid_implies_encoded_valid

end OddRamsey
