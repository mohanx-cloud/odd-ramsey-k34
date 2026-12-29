import Spec

namespace OddRamsey

/-- The saved coloring, indexed by ordered vertex values. -/
def witnessK7R5 (u v : Fin 7) : Fin 5 :=
  match u.val, v.val with
  | 0, 1 => 3
  | 0, 2 => 2
  | 0, 3 => 2
  | 0, 4 => 3
  | 0, 5 => 1
  | 0, 6 => 4
  | 1, 2 => 2
  | 1, 3 => 3
  | 1, 4 => 1
  | 1, 5 => 2
  | 1, 6 => 0
  | 2, 3 => 3
  | 2, 4 => 4
  | 2, 5 => 1
  | 2, 6 => 4
  | 3, 4 => 4
  | 3, 5 => 2
  | 3, 6 => 1
  | 4, 5 => 2
  | 4, 6 => 0
  | 5, 6 => 4
  | _, _ => 0

/-- Cut (0, 1, 2) versus (3, 4, 5, 6) has odd color 0. -/
theorem witness_cut_00 : OddCopy witnessK7R5 (fun i => if i = 0 then 0 else if i = 1 then 1 else 2) (fun i => if i = 0 then 3 else if i = 1 then 4 else if i = 2 then 5 else 6) := by
  refine ⟨0, ?_⟩
  decide

/-- Cut (0, 1, 3) versus (2, 4, 5, 6) has odd color 0. -/
theorem witness_cut_01 : OddCopy witnessK7R5 (fun i => if i = 0 then 0 else if i = 1 then 1 else 3) (fun i => if i = 0 then 2 else if i = 1 then 4 else if i = 2 then 5 else 6) := by
  refine ⟨0, ?_⟩
  decide

/-- Cut (0, 1, 4) versus (2, 3, 5, 6) has odd color 1. -/
theorem witness_cut_02 : OddCopy witnessK7R5 (fun i => if i = 0 then 0 else if i = 1 then 1 else 4) (fun i => if i = 0 then 2 else if i = 1 then 3 else if i = 2 then 5 else 6) := by
  refine ⟨1, ?_⟩
  decide

/-- Cut (0, 1, 5) versus (2, 3, 4, 6) has odd color 0. -/
theorem witness_cut_03 : OddCopy witnessK7R5 (fun i => if i = 0 then 0 else if i = 1 then 1 else 5) (fun i => if i = 0 then 2 else if i = 1 then 3 else if i = 2 then 4 else 6) := by
  refine ⟨0, ?_⟩
  decide

/-- Cut (0, 1, 6) versus (2, 3, 4, 5) has odd color 0. -/
theorem witness_cut_04 : OddCopy witnessK7R5 (fun i => if i = 0 then 0 else if i = 1 then 1 else 6) (fun i => if i = 0 then 2 else if i = 1 then 3 else if i = 2 then 4 else 5) := by
  refine ⟨0, ?_⟩
  decide

/-- Cut (0, 2, 3) versus (1, 4, 5, 6) has odd color 1. -/
theorem witness_cut_05 : OddCopy witnessK7R5 (fun i => if i = 0 then 0 else if i = 1 then 2 else 3) (fun i => if i = 0 then 1 else if i = 1 then 4 else if i = 2 then 5 else 6) := by
  refine ⟨1, ?_⟩
  decide

/-- Cut (0, 2, 4) versus (1, 3, 5, 6) has odd color 0. -/
theorem witness_cut_06 : OddCopy witnessK7R5 (fun i => if i = 0 then 0 else if i = 1 then 2 else 4) (fun i => if i = 0 then 1 else if i = 1 then 3 else if i = 2 then 5 else 6) := by
  refine ⟨0, ?_⟩
  decide

/-- Cut (0, 2, 5) versus (1, 3, 4, 6) has odd color 2. -/
theorem witness_cut_07 : OddCopy witnessK7R5 (fun i => if i = 0 then 0 else if i = 1 then 2 else 5) (fun i => if i = 0 then 1 else if i = 1 then 3 else if i = 2 then 4 else 6) := by
  refine ⟨2, ?_⟩
  decide

/-- Cut (0, 2, 6) versus (1, 3, 4, 5) has odd color 1. -/
theorem witness_cut_08 : OddCopy witnessK7R5 (fun i => if i = 0 then 0 else if i = 1 then 2 else 6) (fun i => if i = 0 then 1 else if i = 1 then 3 else if i = 2 then 4 else 5) := by
  refine ⟨1, ?_⟩
  decide

/-- Cut (0, 3, 4) versus (1, 2, 5, 6) has odd color 0. -/
theorem witness_cut_09 : OddCopy witnessK7R5 (fun i => if i = 0 then 0 else if i = 1 then 3 else 4) (fun i => if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 5 else 6) := by
  refine ⟨0, ?_⟩
  decide

/-- Cut (0, 3, 5) versus (1, 2, 4, 6) has odd color 2. -/
theorem witness_cut_10 : OddCopy witnessK7R5 (fun i => if i = 0 then 0 else if i = 1 then 3 else 5) (fun i => if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 4 else 6) := by
  refine ⟨2, ?_⟩
  decide

/-- Cut (0, 3, 6) versus (1, 2, 4, 5) has odd color 1. -/
theorem witness_cut_11 : OddCopy witnessK7R5 (fun i => if i = 0 then 0 else if i = 1 then 3 else 6) (fun i => if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 4 else 5) := by
  refine ⟨1, ?_⟩
  decide

/-- Cut (0, 4, 5) versus (1, 2, 3, 6) has odd color 0. -/
theorem witness_cut_12 : OddCopy witnessK7R5 (fun i => if i = 0 then 0 else if i = 1 then 4 else 5) (fun i => if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 3 else 6) := by
  refine ⟨0, ?_⟩
  decide

/-- Cut (0, 4, 6) versus (1, 2, 3, 5) has odd color 0. -/
theorem witness_cut_13 : OddCopy witnessK7R5 (fun i => if i = 0 then 0 else if i = 1 then 4 else 6) (fun i => if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 3 else 5) := by
  refine ⟨0, ?_⟩
  decide

/-- Cut (0, 5, 6) versus (1, 2, 3, 4) has odd color 2. -/
theorem witness_cut_14 : OddCopy witnessK7R5 (fun i => if i = 0 then 0 else if i = 1 then 5 else 6) (fun i => if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 3 else 4) := by
  refine ⟨2, ?_⟩
  decide

/-- Cut (1, 2, 3) versus (0, 4, 5, 6) has odd color 0. -/
theorem witness_cut_15 : OddCopy witnessK7R5 (fun i => if i = 0 then 1 else if i = 1 then 2 else 3) (fun i => if i = 0 then 0 else if i = 1 then 4 else if i = 2 then 5 else 6) := by
  refine ⟨0, ?_⟩
  decide

/-- Cut (1, 2, 4) versus (0, 3, 5, 6) has odd color 1. -/
theorem witness_cut_16 : OddCopy witnessK7R5 (fun i => if i = 0 then 1 else if i = 1 then 2 else 4) (fun i => if i = 0 then 0 else if i = 1 then 3 else if i = 2 then 5 else 6) := by
  refine ⟨1, ?_⟩
  decide

/-- Cut (1, 2, 5) versus (0, 3, 4, 6) has odd color 0. -/
theorem witness_cut_17 : OddCopy witnessK7R5 (fun i => if i = 0 then 1 else if i = 1 then 2 else 5) (fun i => if i = 0 then 0 else if i = 1 then 3 else if i = 2 then 4 else 6) := by
  refine ⟨0, ?_⟩
  decide

/-- Cut (1, 2, 6) versus (0, 3, 4, 5) has odd color 0. -/
theorem witness_cut_18 : OddCopy witnessK7R5 (fun i => if i = 0 then 1 else if i = 1 then 2 else 6) (fun i => if i = 0 then 0 else if i = 1 then 3 else if i = 2 then 4 else 5) := by
  refine ⟨0, ?_⟩
  decide

/-- Cut (1, 3, 4) versus (0, 2, 5, 6) has odd color 1. -/
theorem witness_cut_19 : OddCopy witnessK7R5 (fun i => if i = 0 then 1 else if i = 1 then 3 else 4) (fun i => if i = 0 then 0 else if i = 1 then 2 else if i = 2 then 5 else 6) := by
  refine ⟨1, ?_⟩
  decide

/-- Cut (1, 3, 5) versus (0, 2, 4, 6) has odd color 0. -/
theorem witness_cut_20 : OddCopy witnessK7R5 (fun i => if i = 0 then 1 else if i = 1 then 3 else 5) (fun i => if i = 0 then 0 else if i = 1 then 2 else if i = 2 then 4 else 6) := by
  refine ⟨0, ?_⟩
  decide

/-- Cut (1, 3, 6) versus (0, 2, 4, 5) has odd color 0. -/
theorem witness_cut_21 : OddCopy witnessK7R5 (fun i => if i = 0 then 1 else if i = 1 then 3 else 6) (fun i => if i = 0 then 0 else if i = 1 then 2 else if i = 2 then 4 else 5) := by
  refine ⟨0, ?_⟩
  decide

/-- Cut (1, 4, 5) versus (0, 2, 3, 6) has odd color 3. -/
theorem witness_cut_22 : OddCopy witnessK7R5 (fun i => if i = 0 then 1 else if i = 1 then 4 else 5) (fun i => if i = 0 then 0 else if i = 1 then 2 else if i = 2 then 3 else 6) := by
  refine ⟨3, ?_⟩
  decide

/-- Cut (1, 4, 6) versus (0, 2, 3, 5) has odd color 1. -/
theorem witness_cut_23 : OddCopy witnessK7R5 (fun i => if i = 0 then 1 else if i = 1 then 4 else 6) (fun i => if i = 0 then 0 else if i = 1 then 2 else if i = 2 then 3 else 5) := by
  refine ⟨1, ?_⟩
  decide

/-- Cut (1, 5, 6) versus (0, 2, 3, 4) has odd color 0. -/
theorem witness_cut_24 : OddCopy witnessK7R5 (fun i => if i = 0 then 1 else if i = 1 then 5 else 6) (fun i => if i = 0 then 0 else if i = 1 then 2 else if i = 2 then 3 else 4) := by
  refine ⟨0, ?_⟩
  decide

/-- Cut (2, 3, 4) versus (0, 1, 5, 6) has odd color 0. -/
theorem witness_cut_25 : OddCopy witnessK7R5 (fun i => if i = 0 then 2 else if i = 1 then 3 else 4) (fun i => if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 5 else 6) := by
  refine ⟨0, ?_⟩
  decide

/-- Cut (2, 3, 5) versus (0, 1, 4, 6) has odd color 2. -/
theorem witness_cut_26 : OddCopy witnessK7R5 (fun i => if i = 0 then 2 else if i = 1 then 3 else 5) (fun i => if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 4 else 6) := by
  refine ⟨2, ?_⟩
  decide

/-- Cut (2, 3, 6) versus (0, 1, 4, 5) has odd color 1. -/
theorem witness_cut_27 : OddCopy witnessK7R5 (fun i => if i = 0 then 2 else if i = 1 then 3 else 6) (fun i => if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 4 else 5) := by
  refine ⟨1, ?_⟩
  decide

/-- Cut (2, 4, 5) versus (0, 1, 3, 6) has odd color 0. -/
theorem witness_cut_28 : OddCopy witnessK7R5 (fun i => if i = 0 then 2 else if i = 1 then 4 else 5) (fun i => if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 3 else 6) := by
  refine ⟨0, ?_⟩
  decide

/-- Cut (2, 4, 6) versus (0, 1, 3, 5) has odd color 0. -/
theorem witness_cut_29 : OddCopy witnessK7R5 (fun i => if i = 0 then 2 else if i = 1 then 4 else 6) (fun i => if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 3 else 5) := by
  refine ⟨0, ?_⟩
  decide

/-- Cut (2, 5, 6) versus (0, 1, 3, 4) has odd color 2. -/
theorem witness_cut_30 : OddCopy witnessK7R5 (fun i => if i = 0 then 2 else if i = 1 then 5 else 6) (fun i => if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 3 else 4) := by
  refine ⟨2, ?_⟩
  decide

/-- Cut (3, 4, 5) versus (0, 1, 2, 6) has odd color 0. -/
theorem witness_cut_31 : OddCopy witnessK7R5 (fun i => if i = 0 then 3 else if i = 1 then 4 else 5) (fun i => if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 2 else 6) := by
  refine ⟨0, ?_⟩
  decide

/-- Cut (3, 4, 6) versus (0, 1, 2, 5) has odd color 0. -/
theorem witness_cut_32 : OddCopy witnessK7R5 (fun i => if i = 0 then 3 else if i = 1 then 4 else 6) (fun i => if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 2 else 5) := by
  refine ⟨0, ?_⟩
  decide

/-- Cut (3, 5, 6) versus (0, 1, 2, 4) has odd color 2. -/
theorem witness_cut_33 : OddCopy witnessK7R5 (fun i => if i = 0 then 3 else if i = 1 then 5 else 6) (fun i => if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 2 else 4) := by
  refine ⟨2, ?_⟩
  decide

/-- Cut (4, 5, 6) versus (0, 1, 2, 3) has odd color 0. -/
theorem witness_cut_34 : OddCopy witnessK7R5 (fun i => if i = 0 then 4 else if i = 1 then 5 else 6) (fun i => if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 2 else 3) := by
  refine ⟨0, ?_⟩
  decide

private def edgeList {n r : Nat} (c : Fin n → Fin n → Fin r)
    (as bs : List (Fin n)) : List (Fin r) :=
  as.flatMap fun u => bs.map fun v => edgeColor c u v

private theorem edgeList_perm {n r : Nat} (c : Fin n → Fin n → Fin r)
    (as as' bs bs' : List (Fin n)) (ha : List.Perm as as') (hb : List.Perm bs bs') :
    List.Perm (edgeList c as bs) (edgeList c as' bs') := by
  have h1 : List.Perm (edgeList c as bs) (edgeList c as' bs) := by
    exact ha.flatMap_right _
  have h2 : List.Perm (edgeList c as' bs) (edgeList c as' bs') := by
    clear ha h1 as
    induction as' with
    | nil => exact List.Perm.nil
    | cons a rest ih =>
      exact (hb.map (edgeColor c a)).append ih
  exact h1.trans h2

theorem oddCopy_perm {n r : Nat} (c : Fin n → Fin n → Fin r)
    (a a' : Fin 3 → Fin n) (b b' : Fin 4 → Fin n)
    (ha : List.Perm ((List.finRange 3).map a) ((List.finRange 3).map a'))
    (hb : List.Perm ((List.finRange 4).map b) ((List.finRange 4).map b')) :
    OddCopy c a b → OddCopy c a' b' := by
  intro ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hp := edgeList_perm c _ _ _ _ ha hb
  have hlen := (hp.filter (· == k)).length_eq
  simp only [edgeList, List.flatMap_map, List.map_map, Function.comp_def] at hlen
  rw [← hlen]
  exact hk
#print axioms oddCopy_perm


set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem canonical_left : ∀ a b c : Fin 7, ([a,b,c] : List (Fin 7)).Nodup →
  (List.Perm [a,b,c] [0,1,2] ∨
   List.Perm [a,b,c] [0,1,3] ∨
   List.Perm [a,b,c] [0,1,4] ∨
   List.Perm [a,b,c] [0,1,5] ∨
   List.Perm [a,b,c] [0,1,6] ∨
   List.Perm [a,b,c] [0,2,3] ∨
   List.Perm [a,b,c] [0,2,4] ∨
   List.Perm [a,b,c] [0,2,5] ∨
   List.Perm [a,b,c] [0,2,6] ∨
   List.Perm [a,b,c] [0,3,4] ∨
   List.Perm [a,b,c] [0,3,5] ∨
   List.Perm [a,b,c] [0,3,6] ∨
   List.Perm [a,b,c] [0,4,5] ∨
   List.Perm [a,b,c] [0,4,6] ∨
   List.Perm [a,b,c] [0,5,6] ∨
   List.Perm [a,b,c] [1,2,3] ∨
   List.Perm [a,b,c] [1,2,4] ∨
   List.Perm [a,b,c] [1,2,5] ∨
   List.Perm [a,b,c] [1,2,6] ∨
   List.Perm [a,b,c] [1,3,4] ∨
   List.Perm [a,b,c] [1,3,5] ∨
   List.Perm [a,b,c] [1,3,6] ∨
   List.Perm [a,b,c] [1,4,5] ∨
   List.Perm [a,b,c] [1,4,6] ∨
   List.Perm [a,b,c] [1,5,6] ∨
   List.Perm [a,b,c] [2,3,4] ∨
   List.Perm [a,b,c] [2,3,5] ∨
   List.Perm [a,b,c] [2,3,6] ∨
   List.Perm [a,b,c] [2,4,5] ∨
   List.Perm [a,b,c] [2,4,6] ∨
   List.Perm [a,b,c] [2,5,6] ∨
   List.Perm [a,b,c] [3,4,5] ∨
   List.Perm [a,b,c] [3,4,6] ∨
   List.Perm [a,b,c] [3,5,6] ∨
   List.Perm [a,b,c] [4,5,6]) := by decide

private theorem complement_00 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([0,1,2] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [3,4,5,6] := by decide

private theorem complement_01 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([0,1,3] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [2,4,5,6] := by decide

private theorem complement_02 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([0,1,4] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [2,3,5,6] := by decide

private theorem complement_03 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([0,1,5] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [2,3,4,6] := by decide

private theorem complement_04 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([0,1,6] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [2,3,4,5] := by decide

private theorem complement_05 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([0,2,3] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [1,4,5,6] := by decide

private theorem complement_06 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([0,2,4] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [1,3,5,6] := by decide

private theorem complement_07 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([0,2,5] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [1,3,4,6] := by decide

private theorem complement_08 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([0,2,6] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [1,3,4,5] := by decide

private theorem complement_09 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([0,3,4] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [1,2,5,6] := by decide

private theorem complement_10 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([0,3,5] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [1,2,4,6] := by decide

private theorem complement_11 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([0,3,6] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [1,2,4,5] := by decide

private theorem complement_12 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([0,4,5] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [1,2,3,6] := by decide

private theorem complement_13 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([0,4,6] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [1,2,3,5] := by decide

private theorem complement_14 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([0,5,6] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [1,2,3,4] := by decide

private theorem complement_15 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([1,2,3] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [0,4,5,6] := by decide

private theorem complement_16 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([1,2,4] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [0,3,5,6] := by decide

private theorem complement_17 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([1,2,5] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [0,3,4,6] := by decide

private theorem complement_18 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([1,2,6] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [0,3,4,5] := by decide

private theorem complement_19 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([1,3,4] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [0,2,5,6] := by decide

private theorem complement_20 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([1,3,5] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [0,2,4,6] := by decide

private theorem complement_21 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([1,3,6] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [0,2,4,5] := by decide

private theorem complement_22 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([1,4,5] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [0,2,3,6] := by decide

private theorem complement_23 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([1,4,6] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [0,2,3,5] := by decide

private theorem complement_24 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([1,5,6] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [0,2,3,4] := by decide

private theorem complement_25 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([2,3,4] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [0,1,5,6] := by decide

private theorem complement_26 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([2,3,5] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [0,1,4,6] := by decide

private theorem complement_27 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([2,3,6] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [0,1,4,5] := by decide

private theorem complement_28 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([2,4,5] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [0,1,3,6] := by decide

private theorem complement_29 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([2,4,6] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [0,1,3,5] := by decide

private theorem complement_30 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([2,5,6] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [0,1,3,4] := by decide

private theorem complement_31 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([3,4,5] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [0,1,2,6] := by decide

private theorem complement_32 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([3,4,6] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [0,1,2,5] := by decide

private theorem complement_33 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([3,5,6] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [0,1,2,4] := by decide

private theorem complement_34 : ∀ d e f g : Fin 7, ([d,e,f,g] : List (Fin 7)).Nodup →
  (∀ x ∈ ([4,5,6] : List (Fin 7)), x ∉ ([d,e,f,g] : List (Fin 7))) →
  List.Perm [d,e,f,g] [0,1,2,3] := by decide

theorem witnessK7R5_valid : Valid witnessK7R5 := by
  intro a b ha hb hab
  have a01 : a 0 ≠ a 1 := by
    intro h
    have hidx := ha 0 1 h
    exact (by decide : (0 : Fin 3) ≠ 1) hidx
  have a02 : a 0 ≠ a 2 := by
    intro h
    have hidx := ha 0 2 h
    exact (by decide : (0 : Fin 3) ≠ 2) hidx
  have a12 : a 1 ≠ a 2 := by
    intro h
    have hidx := ha 1 2 h
    exact (by decide : (1 : Fin 3) ≠ 2) hidx
  have b01 : b 0 ≠ b 1 := by
    intro h
    have hidx := hb 0 1 h
    exact (by decide : (0 : Fin 4) ≠ 1) hidx
  have b02 : b 0 ≠ b 2 := by
    intro h
    have hidx := hb 0 2 h
    exact (by decide : (0 : Fin 4) ≠ 2) hidx
  have b03 : b 0 ≠ b 3 := by
    intro h
    have hidx := hb 0 3 h
    exact (by decide : (0 : Fin 4) ≠ 3) hidx
  have b12 : b 1 ≠ b 2 := by
    intro h
    have hidx := hb 1 2 h
    exact (by decide : (1 : Fin 4) ≠ 2) hidx
  have b13 : b 1 ≠ b 3 := by
    intro h
    have hidx := hb 1 3 h
    exact (by decide : (1 : Fin 4) ≠ 3) hidx
  have b23 : b 2 ≠ b 3 := by
    intro h
    have hidx := hb 2 3 h
    exact (by decide : (2 : Fin 4) ≠ 3) hidx
  have ab00 : a 0 ≠ b 0 := hab 0 0
  have ab01 : a 0 ≠ b 1 := hab 0 1
  have ab02 : a 0 ≠ b 2 := hab 0 2
  have ab03 : a 0 ≠ b 3 := hab 0 3
  have ab10 : a 1 ≠ b 0 := hab 1 0
  have ab11 : a 1 ≠ b 1 := hab 1 1
  have ab12 : a 1 ≠ b 2 := hab 1 2
  have ab13 : a 1 ≠ b 3 := hab 1 3
  have ab20 : a 2 ≠ b 0 := hab 2 0
  have ab21 : a 2 ≠ b 1 := hab 2 1
  have ab22 : a 2 ≠ b 2 := hab 2 2
  have ab23 : a 2 ≠ b 3 := hab 2 3
  have an : ([a 0,a 1,a 2] : List (Fin 7)).Nodup := by simp [List.nodup_cons, *]
  have bn : ([b 0,b 1,b 2,b 3] : List (Fin 7)).Nodup := by simp [List.nodup_cons, *]
  have dis : ∀ x ∈ ([a 0,a 1,a 2] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
    intro x hx hy
    simp only [List.mem_cons, List.mem_singleton] at hx hy
    rcases hx with h | h | h <;> rcases hy with h' | h' | h' | h' <;> simp_all [eq_comm]
  have hc := canonical_left (a 0) (a 1) (a 2) an
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have hdis : ∀ x ∈ ([0,1,2] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_00 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 0 else if i = 1 then 1 else 2) a (fun i => if i = 0 then 3 else if i = 1 then 4 else if i = 2 then 5 else 6) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_00
  · have hdis : ∀ x ∈ ([0,1,3] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_01 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 0 else if i = 1 then 1 else 3) a (fun i => if i = 0 then 2 else if i = 1 then 4 else if i = 2 then 5 else 6) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_01
  · have hdis : ∀ x ∈ ([0,1,4] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_02 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 0 else if i = 1 then 1 else 4) a (fun i => if i = 0 then 2 else if i = 1 then 3 else if i = 2 then 5 else 6) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_02
  · have hdis : ∀ x ∈ ([0,1,5] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_03 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 0 else if i = 1 then 1 else 5) a (fun i => if i = 0 then 2 else if i = 1 then 3 else if i = 2 then 4 else 6) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_03
  · have hdis : ∀ x ∈ ([0,1,6] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_04 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 0 else if i = 1 then 1 else 6) a (fun i => if i = 0 then 2 else if i = 1 then 3 else if i = 2 then 4 else 5) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_04
  · have hdis : ∀ x ∈ ([0,2,3] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_05 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 0 else if i = 1 then 2 else 3) a (fun i => if i = 0 then 1 else if i = 1 then 4 else if i = 2 then 5 else 6) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_05
  · have hdis : ∀ x ∈ ([0,2,4] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_06 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 0 else if i = 1 then 2 else 4) a (fun i => if i = 0 then 1 else if i = 1 then 3 else if i = 2 then 5 else 6) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_06
  · have hdis : ∀ x ∈ ([0,2,5] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_07 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 0 else if i = 1 then 2 else 5) a (fun i => if i = 0 then 1 else if i = 1 then 3 else if i = 2 then 4 else 6) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_07
  · have hdis : ∀ x ∈ ([0,2,6] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_08 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 0 else if i = 1 then 2 else 6) a (fun i => if i = 0 then 1 else if i = 1 then 3 else if i = 2 then 4 else 5) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_08
  · have hdis : ∀ x ∈ ([0,3,4] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_09 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 0 else if i = 1 then 3 else 4) a (fun i => if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 5 else 6) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_09
  · have hdis : ∀ x ∈ ([0,3,5] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_10 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 0 else if i = 1 then 3 else 5) a (fun i => if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 4 else 6) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_10
  · have hdis : ∀ x ∈ ([0,3,6] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_11 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 0 else if i = 1 then 3 else 6) a (fun i => if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 4 else 5) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_11
  · have hdis : ∀ x ∈ ([0,4,5] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_12 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 0 else if i = 1 then 4 else 5) a (fun i => if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 3 else 6) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_12
  · have hdis : ∀ x ∈ ([0,4,6] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_13 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 0 else if i = 1 then 4 else 6) a (fun i => if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 3 else 5) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_13
  · have hdis : ∀ x ∈ ([0,5,6] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_14 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 0 else if i = 1 then 5 else 6) a (fun i => if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 3 else 4) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_14
  · have hdis : ∀ x ∈ ([1,2,3] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_15 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 1 else if i = 1 then 2 else 3) a (fun i => if i = 0 then 0 else if i = 1 then 4 else if i = 2 then 5 else 6) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_15
  · have hdis : ∀ x ∈ ([1,2,4] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_16 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 1 else if i = 1 then 2 else 4) a (fun i => if i = 0 then 0 else if i = 1 then 3 else if i = 2 then 5 else 6) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_16
  · have hdis : ∀ x ∈ ([1,2,5] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_17 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 1 else if i = 1 then 2 else 5) a (fun i => if i = 0 then 0 else if i = 1 then 3 else if i = 2 then 4 else 6) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_17
  · have hdis : ∀ x ∈ ([1,2,6] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_18 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 1 else if i = 1 then 2 else 6) a (fun i => if i = 0 then 0 else if i = 1 then 3 else if i = 2 then 4 else 5) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_18
  · have hdis : ∀ x ∈ ([1,3,4] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_19 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 1 else if i = 1 then 3 else 4) a (fun i => if i = 0 then 0 else if i = 1 then 2 else if i = 2 then 5 else 6) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_19
  · have hdis : ∀ x ∈ ([1,3,5] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_20 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 1 else if i = 1 then 3 else 5) a (fun i => if i = 0 then 0 else if i = 1 then 2 else if i = 2 then 4 else 6) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_20
  · have hdis : ∀ x ∈ ([1,3,6] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_21 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 1 else if i = 1 then 3 else 6) a (fun i => if i = 0 then 0 else if i = 1 then 2 else if i = 2 then 4 else 5) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_21
  · have hdis : ∀ x ∈ ([1,4,5] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_22 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 1 else if i = 1 then 4 else 5) a (fun i => if i = 0 then 0 else if i = 1 then 2 else if i = 2 then 3 else 6) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_22
  · have hdis : ∀ x ∈ ([1,4,6] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_23 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 1 else if i = 1 then 4 else 6) a (fun i => if i = 0 then 0 else if i = 1 then 2 else if i = 2 then 3 else 5) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_23
  · have hdis : ∀ x ∈ ([1,5,6] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_24 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 1 else if i = 1 then 5 else 6) a (fun i => if i = 0 then 0 else if i = 1 then 2 else if i = 2 then 3 else 4) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_24
  · have hdis : ∀ x ∈ ([2,3,4] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_25 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 2 else if i = 1 then 3 else 4) a (fun i => if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 5 else 6) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_25
  · have hdis : ∀ x ∈ ([2,3,5] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_26 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 2 else if i = 1 then 3 else 5) a (fun i => if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 4 else 6) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_26
  · have hdis : ∀ x ∈ ([2,3,6] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_27 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 2 else if i = 1 then 3 else 6) a (fun i => if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 4 else 5) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_27
  · have hdis : ∀ x ∈ ([2,4,5] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_28 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 2 else if i = 1 then 4 else 5) a (fun i => if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 3 else 6) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_28
  · have hdis : ∀ x ∈ ([2,4,6] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_29 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 2 else if i = 1 then 4 else 6) a (fun i => if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 3 else 5) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_29
  · have hdis : ∀ x ∈ ([2,5,6] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_30 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 2 else if i = 1 then 5 else 6) a (fun i => if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 3 else 4) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_30
  · have hdis : ∀ x ∈ ([3,4,5] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_31 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 3 else if i = 1 then 4 else 5) a (fun i => if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 2 else 6) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_31
  · have hdis : ∀ x ∈ ([3,4,6] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_32 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 3 else if i = 1 then 4 else 6) a (fun i => if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 2 else 5) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_32
  · have hdis : ∀ x ∈ ([3,5,6] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_33 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 3 else if i = 1 then 5 else 6) a (fun i => if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 2 else 4) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_33
  · have hdis : ∀ x ∈ ([4,5,6] : List (Fin 7)), x ∉ ([b 0,b 1,b 2,b 3] : List (Fin 7)) := by
      intro x hx
      exact dis x (h.mem_iff.mpr hx)
    have hp := complement_34 (b 0) (b 1) (b 2) (b 3) bn hdis
    apply oddCopy_perm witnessK7R5 (fun i => if i = 0 then 4 else if i = 1 then 5 else 6) a (fun i => if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 2 else 3) b
    · simpa [List.finRange] using h.symm
    · simpa [List.finRange] using hp.symm
    · exact witness_cut_34

theorem exists_valid_k7_r5 : ∃ c : Fin 7 → Fin 7 → Fin 5, Valid c :=
  ⟨witnessK7R5, witnessK7R5_valid⟩

#print axioms exists_valid_k7_r5
end OddRamsey
