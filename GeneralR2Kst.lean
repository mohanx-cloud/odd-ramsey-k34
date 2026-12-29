import Spec

namespace OddRamsey

/-- The standard odd-color condition for every copy of K_{s,t} in K_n. -/
def ValidKst {n r : Nat} (s t : Nat) (c : Fin n → Fin n → Fin r) : Prop :=
  ∀ (a : Fin s → Fin n) (b : Fin t → Fin n),
    (∀ i j, a i = a j → i = j) →
    (∀ i j, b i = b j → i = j) →
    (∀ i j, a i ≠ b j) →
    ∃ k : Fin r,
      (((List.finRange s).flatMap fun i =>
        (List.finRange t).map fun j => edgeColor c (a i) (b j)).filter (· == k)).length % 2 = 1

/-- XOR a Boolean indicator over a finite list of cuts. -/
def cutXor {α : Type} (cuts : List α) (f : α → Bool) : Bool :=
  cuts.foldr (fun a acc => f a ^^ acc) false

/-- The parity of edge crossings is the XOR of its endpoint membership parities. -/
theorem crossing_xor {α : Type} (cuts : List α) (u v : α → Bool) :
    cutXor cuts (fun a => u a ^^ v a) = (cutXor cuts u ^^ cutXor cuts v) := by
  induction cuts with
  | nil => rfl
  | cons a rest ih =>
    simp only [cutXor, List.foldr_cons] at *
    rw [ih]
    cases u a <;> cases v a <;> cases (List.foldr (fun a acc => u a ^^ acc) false rest) <;>
      cases (List.foldr (fun a acc => v a ^^ acc) false rest) <;> rfl

/-- If every vertex has the same cut-membership parity, every edge occurs evenly. -/
theorem even_edge_incidence {α : Type} (cuts : List α) (u v : α → Bool)
    (h : cutXor cuts u = cutXor cuts v) :
    cutXor cuts (fun a => u a ^^ v a) = false := by
  rw [crossing_xor, h]
  cases cutXor cuts v <;> rfl

theorem cutXor_cons {α : Type} (a : α) (xs : List α) (f : α → Bool) :
    cutXor (a :: xs) f = (f a ^^ cutXor xs f) := rfl

theorem cutXor_false {α : Type} (xs : List α) :
    cutXor xs (fun _ => false) = false := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [cutXor_cons, ih]

/-- Double counting crossings modulo two permits summing cuts or edges first. -/
theorem crossing_double_count {α β : Type} (cuts : List α) (edges : List β)
    (crosses : α → β → Bool) :
    cutXor cuts (fun a => cutXor edges (crosses a)) =
      cutXor edges (fun e => cutXor cuts (fun a => crosses a e)) := by
  induction cuts with
  | nil =>
    change false = cutXor edges (fun _ => false)
    rw [cutXor_false]
  | cons a xs ih =>
    simp only [cutXor_cons, ih, ← crossing_xor]

theorem cutXor_eq_false_of_all {α : Type} (xs : List α) (f : α → Bool)
    (h : ∀ x ∈ xs, f x = false) : cutXor xs f = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [cutXor_cons, h x (by simp), ih (by intro y hy; exact h y (by simp [hy]))]
    rfl

/-- An odd total cut parity is impossible when every edge occurs evenly. -/
theorem parity_obstruction {α β : Type} (cuts : List α) (edges : List β)
    (crosses : α → β → Bool)
    (odd_cuts : cutXor cuts (fun a => cutXor edges (crosses a)) = true)
    (even_edges : ∀ e ∈ edges, cutXor cuts (fun a => crosses a e) = false) : False := by
  rw [crossing_double_count] at odd_cuts
  have hz := cutXor_eq_false_of_all edges (fun e => cutXor cuts (fun a => crosses a e)) even_edges
  rw [hz] at odd_cuts
  cases odd_cuts

private theorem split_binary (xs : List (Fin 2)) :
    (xs.filter (· == 0)).length + (xs.filter (· == 1)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x = 0 ∨ x = 1 := by have := x.isLt; omega
    rcases hx with hx | hx <;> subst x <;> simp [List.filter_cons, ih] <;> omega

theorem odd_binary_color (xs : List (Fin 2)) (he : xs.length % 2 = 0)
    (h : ∃ k : Fin 2, (xs.filter (· == k)).length % 2 = 1) :
    (xs.filter (· == 1)).length % 2 = 1 := by
  obtain ⟨k, hk⟩ := h
  have hsplit := split_binary xs
  have hk' : k = 0 ∨ k = 1 := by have := k.isLt; omega
  rcases hk' with hk' | hk' <;> subst k <;> omega
 theorem count_parity {α : Type} (xs : List α) (f : α → Bool) :
    cutXor xs f = decide ((xs.filter f).length % 2 = 1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [cutXor_cons, ih]
    cases hx : f x <;> simp [List.filter_cons, hx]
    all_goals cases h : decide ((xs.filter f).length % 2 = 1) <;> simp_all <;> omega
 theorem valid_copy_color1 {n s t : Nat} (c : Fin n → Fin n → Fin 2)
    (a : Fin s → Fin n) (b : Fin t → Fin n)
    (heven : (s * t) % 2 = 0)
    (h : ∃ k : Fin 2,
      (((List.finRange s).flatMap fun i =>
        (List.finRange t).map fun j => edgeColor c (a i) (b j)).filter (· == k)).length % 2 = 1) :
    cutXor ((List.finRange s).flatMap fun i =>
      (List.finRange t).map fun j => edgeColor c (a i) (b j)) (· == 1) = true := by
  let xs := (List.finRange s).flatMap fun i =>
      (List.finRange t).map fun j => edgeColor c (a i) (b j)
  have len : xs.length = s * t := by simp [xs, List.length_flatMap, List.map_const']
  have hodd := odd_binary_color xs (by rw [len]; exact heven) h
  rw [count_parity]
  exact decide_eq_true hodd

 theorem validKst_restrict {m n r s t : Nat} (hmn : m ≤ n)
    (c : Fin n → Fin n → Fin r) (h : ValidKst s t c) :
    ValidKst s t (fun (u v : Fin m) => c (Fin.castLE hmn u) (Fin.castLE hmn v)) := by
  intro a b ha hb hab
  have inj : ∀ x y : Fin m, Fin.castLE hmn x = Fin.castLE hmn y → x = y := by
    intro x y eq
    apply Fin.ext
    exact congrArg (fun z : Fin n => z.val) eq
  have h' := h (fun i => Fin.castLE hmn (a i)) (fun j => Fin.castLE hmn (b j))
    (by intro i j eq; exact ha i j (inj _ _ eq))
    (by intro i j eq; exact hb i j (inj _ _ eq))
    (by intro i j eq; exact hab i j (inj _ _ eq))
  simpa [edgeColor, Fin.castLE] using h'

def cyclicPart {s n : Nat} (_h : s ≤ n) (start : Fin n) (i : Fin s) : Fin n :=
  ⟨(start.val + i.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt start.isLt)⟩
theorem cyclicPart_injective {s n : Nat} (h : s ≤ n) (start : Fin n) :
    ∀ i j : Fin s, cyclicPart h start i = cyclicPart h start j → i = j := by
  intro i j heq
  apply Fin.ext
  have hv := congrArg (fun k : Fin n => k.val) heq
  change (start.val + i.val) % n = (start.val + j.val) % n at hv
  have hi := i.isLt
  have hj := j.isLt
  have hp := start.isLt
  have mod_small (x : Nat) (hx : x < n + n) : x % n = if x < n then x else x - n := by
    split
    next hl => exact Nat.mod_eq_of_lt hl
    next hl =>
      have hle : n ≤ x := by omega
      rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
  rw [mod_small _ (by omega), mod_small _ (by omega)] at hv
  split at hv <;> split at hv <;> omega

/-- Clockwise offset of v from start in a cyclic order. -/
def cyclicOffset {n : Nat} (start v : Fin n) : Fin n :=
  ⟨if start.val ≤ v.val then v.val - start.val else n - (start.val - v.val), by
    have hs := start.isLt
    have hv := v.isLt
    split <;> omega⟩

theorem cyclicOffset_spec {n : Nat} (start v : Fin n) :
    cyclicPart (Nat.le_refl n) start (cyclicOffset start v) = v := by
  apply Fin.ext
  change (start.val + (cyclicOffset start v).val) % n = v.val
  have hs := start.isLt
  have hv := v.isLt
  have mod_small (x : Nat) (hx : x < n + n) : x % n = if x < n then x else x - n := by
    split
    next hl => exact Nat.mod_eq_of_lt hl
    next hl =>
      have hle : n ≤ x := by omega
      rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
  simp only [cyclicOffset]
  by_cases h : start.val ≤ v.val
  · simp only [if_pos h]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [if_neg h]
    rw [mod_small _ (by omega)]
    split <;> omega
theorem cyclicPart_mem_iff {s n : Nat} (h : s ≤ n) (start v : Fin n) :
    (∃ i : Fin s, cyclicPart h start i = v) ↔ (cyclicOffset start v).val < s := by
  constructor
  · rintro ⟨i, hi⟩
    have hi' : cyclicPart (Nat.le_refl n) start (Fin.castLE h i) = v := by
      exact hi
    have heq := cyclicPart_injective (Nat.le_refl n) start (Fin.castLE h i)
      (cyclicOffset start v) (hi'.trans (cyclicOffset_spec start v).symm)
    have hv := congrArg (fun z : Fin n => z.val) heq
    change i.val = (cyclicOffset start v).val at hv
    have := i.isLt
    omega
  · intro hi
    let i : Fin s := ⟨(cyclicOffset start v).val, hi⟩
    refine ⟨i, ?_⟩
    have heq : Fin.castLE h i = cyclicOffset start v := by apply Fin.ext; rfl
    have hp := cyclicOffset_spec start v
    rw [← heq] at hp
    exact hp
private theorem nodup_finRange (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ]
    apply List.nodup_cons.mpr
    constructor
    · simp only [List.mem_map, not_exists, not_and]
      intro a ha h
      exact (Fin.succ_ne_zero a) h
    · change List.Pairwise (· ≠ ·) _
      rw [List.pairwise_map]
      change List.Pairwise (· ≠ ·) _ at ih
      exact ih.imp (fun h eq => h (Fin.succ_inj.mp eq))

private theorem nodup_count_one {α : Type} [DecidableEq α] (l : List α) (h : l.Nodup)
    (a : α) (ha : a ∈ l) : l.count a = 1 := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    have hn := List.nodup_cons.mp h
    by_cases hxa : x = a
    · subst x
      simp [List.count_eq_zero_of_not_mem hn.1]
    · have hmem : a ∈ xs := by simpa [hxa, Ne.symm hxa] using ha
      simp [List.count_cons_of_ne hxa, ih hn.2 hmem]

private theorem nodup_map_inj {α β : Type} (l : List α) (f : α → β)
    (h : l.Nodup) (hf : ∀ x y, f x = f y → x = y) : (l.map f).Nodup := by
  change List.Pairwise (· ≠ ·) _
  rw [List.pairwise_map]
  change List.Pairwise (· ≠ ·) _ at h
  exact h.imp (fun hxy eq => hxy (hf _ _ eq))

private theorem finRange_mem {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  change i ∈ List.ofFn (fun i => i)
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

theorem finRange_map_perm {n : Nat} (f : Fin n → Fin n)
    (hf : ∀ x y, f x = f y → x = y) (hs : ∀ y, ∃ x, f x = y) :
    List.Perm ((List.finRange n).map f) (List.finRange n) := by
  apply List.perm_iff_count.mpr
  intro a
  have hn := nodup_finRange n
  have hm := nodup_map_inj (List.finRange n) f hn hf
  obtain ⟨x, hx⟩ := hs a
  have ha : a ∈ (List.finRange n).map f := List.mem_map.mpr ⟨x, finRange_mem x, hx⟩
  rw [nodup_count_one _ hm a ha, nodup_count_one _ hn a (finRange_mem a)]
#print axioms finRange_map_perm

theorem count_finRange_lt (n s : Nat) (h : s ≤ n) :
    ((List.finRange n).filter (fun i => decide (i.val < s))).length = s := by
  induction n generalizing s with
  | zero =>
    have hz : s = 0 := by omega
    subst s
    rfl
  | succ n ih =>
    cases s with
    | zero => simp
    | succ s =>
      rw [List.finRange_succ]
      simp only [List.filter_cons, decide_true, Bool.true_eq, ↓reduceIte,
        List.length_cons, List.filter_map, List.length_map]
      have hs : s ≤ n := by omega
      have hh := ih s hs
      simp only [Fin.val_succ] at *
      simpa [Function.comp_def] using hh
#print axioms count_finRange_lt

theorem cyclicOffset_bijective {n : Nat} (v : Fin n) :
    (∀ x y, cyclicOffset v x = cyclicOffset v y → x = y) ∧
    (∀ y, ∃ x, cyclicOffset v x = y) := by
  constructor
  · intro x y h
    have h' := congrArg (cyclicPart (Nat.le_refl n) v) h
    simpa only [cyclicOffset_spec] using h'
  · intro y
    refine ⟨cyclicPart (Nat.le_refl n) v y, ?_⟩
    apply cyclicPart_injective (Nat.le_refl n) v
    exact cyclicOffset_spec v _

theorem cyclicOffset_count {n s : Nat} (hs : s ≤ n) (v : Fin n) :
    ((List.finRange n).filter (fun i => decide ((cyclicOffset v i).val < s))).length = s := by
  obtain ⟨hi, hs'⟩ := cyclicOffset_bijective v
  have hp := finRange_map_perm (cyclicOffset v) hi hs'
  have hf := (hp.filter (fun i => decide (i.val < s))).length_eq
  simp only [List.filter_map, List.length_map, Function.comp_def] at hf
  rw [hf]
  exact count_finRange_lt n s hs
theorem cyclicOffset_flip {n : Nat} (v i : Fin n) :
    cyclicOffset (cyclicOffset i v) v = i := by
  apply Fin.ext
  have hi := i.isLt
  have hv := v.isLt
  simp only [cyclicOffset]
  split <;> split <;> omega

theorem cyclicOffset_reverse_count {n s : Nat} (hs : s ≤ n) (v : Fin n) :
    ((List.finRange n).filter (fun i => decide ((cyclicOffset i v).val < s))).length = s := by
  have invol (i : Fin n) : cyclicOffset (cyclicOffset i v) v = i := cyclicOffset_flip v i
  have hi : ∀ x y : Fin n, cyclicOffset x v = cyclicOffset y v → x = y := by
    intro x y h
    have hh := congrArg (fun z => cyclicOffset z v) h
    simpa only [invol] using hh
  have hs' : ∀ y : Fin n, ∃ x, cyclicOffset x v = y := by
    intro y
    exact ⟨cyclicOffset y v, invol y⟩
  have hp := finRange_map_perm (fun i => cyclicOffset i v) hi hs'
  have hf := (hp.filter (fun i => decide (i.val < s))).length_eq
  simp only [List.filter_map, List.length_map, Function.comp_def] at hf
  rw [hf]
  exact count_finRange_lt n s hs
#print axioms cyclicOffset_reverse_count
#print axioms cyclicOffset_count


def intervalLeft (s t : Nat) (start : Fin (s+t)) (i : Fin s) : Fin (s+t) :=
  cyclicPart (Nat.le_refl (s+t)) start ⟨i.val, by have := i.isLt; omega⟩

def intervalRight (s t : Nat) (start : Fin (s+t)) (j : Fin t) : Fin (s+t) :=
  cyclicPart (Nat.le_refl (s+t)) start ⟨s+j.val, by have := j.isLt; omega⟩

theorem intervalLeft_inj (s t : Nat) (start : Fin (s+t)) :
    ∀ i j, intervalLeft s t start i = intervalLeft s t start j → i = j := by
  intro i j h
  have hh := cyclicPart_injective (Nat.le_refl (s+t)) start _ _ h
  apply Fin.ext
  exact congrArg (fun x : Fin (s+t) => x.val) hh

theorem intervalRight_inj (s t : Nat) (start : Fin (s+t)) :
    ∀ i j, intervalRight s t start i = intervalRight s t start j → i = j := by
  intro i j h
  have hh := cyclicPart_injective (Nat.le_refl (s+t)) start _ _ h
  have hv := congrArg (fun x : Fin (s+t) => x.val) hh
  apply Fin.ext
  change s + i.val = s + j.val at hv
  omega

theorem interval_disjoint (s t : Nat) (start : Fin (s+t)) :
    ∀ i j, intervalLeft s t start i ≠ intervalRight s t start j := by
  intro i j h
  have hh := cyclicPart_injective (Nat.le_refl (s+t)) start _ _ h
  have hv := congrArg (fun x : Fin (s+t) => x.val) hh
  have hi := i.isLt
  change i.val = s + j.val at hv
  omega
theorem valid_cyclic_cut (s t : Nat) (c : Fin (s+t) → Fin (s+t) → Fin 2)
    (hc : ValidKst s t c) (he : s*t % 2 = 0) (start : Fin (s+t)) :
    cutXor ((List.finRange s).flatMap fun i =>
      (List.finRange t).map fun j => edgeColor c (intervalLeft s t start i) (intervalRight s t start j)) (· == 1) = true := by
  apply valid_copy_color1 c _ _ he
  exact hc _ _ (intervalLeft_inj s t start) (intervalRight_inj s t start) (interval_disjoint s t start)

theorem cyclic_vertex_parity {n s : Nat} (hs : s ≤ n) (odd : s % 2 = 1) (v : Fin n) :
    cutXor (List.finRange n) (fun start => decide ((cyclicOffset start v).val < s)) = true := by
  rw [count_parity, cyclicOffset_reverse_count hs v]
  simp [odd]

theorem cyclic_edges_even {n s : Nat} (hs : s ≤ n) (odd : s % 2 = 1) (u v : Fin n) :
    cutXor (List.finRange n) (fun start =>
      decide ((cyclicOffset start u).val < s) ^^ decide ((cyclicOffset start v).val < s)) = false := by
  apply even_edge_incidence
  rw [cyclic_vertex_parity hs odd u, cyclic_vertex_parity hs odd v]

#print axioms interval_disjoint
#print axioms valid_cyclic_cut
#print axioms cyclic_edges_even


theorem cyclic_family_obstruction {n s : Nat} (hs : s ≤ n) (odd_s : s % 2 = 1)
    (odd_n : n % 2 = 1) {β : Type} (edges : List β)
    (u v : β → Fin n) (active : β → Bool)
    (odd_cut : ∀ start : Fin n, cutXor edges (fun e =>
       (decide ((cyclicOffset start (u e)).val < s) ^^
        decide ((cyclicOffset start (v e)).val < s)) && active e) = true) : False := by
  let crosses := fun start e =>
    (decide ((cyclicOffset start (u e)).val < s) ^^
     decide ((cyclicOffset start (v e)).val < s)) && active e
  apply parity_obstruction (List.finRange n) edges crosses
  · rw [count_parity]
    have hfilter : (List.finRange n).filter (fun start => cutXor edges (crosses start)) = List.finRange n := by
      apply List.filter_eq_self.mpr
      intro start _
      exact odd_cut start
    rw [hfilter, List.length_finRange]
    simp [odd_n]
  · intro e _
    dsimp [crosses]
    cases h : active e with
    | false => simp [h, cutXor_false]
    | true => simpa [h] using cyclic_edges_even hs odd_s (u e) (v e)
#print axioms cyclic_family_obstruction


theorem no_valid_given_edge_encoding (s t : Nat) (odd_s : s % 2 = 1)
    (even_t : t % 2 = 0) {β : Type} (edges : List β)
    (u v : β → Fin (s+t)) (c : Fin (s+t) → Fin (s+t) → Fin 2)
    (hencode : ∀ start : Fin (s+t),
      cutXor edges (fun e =>
        (decide ((cyclicOffset start (u e)).val < s) ^^
         decide ((cyclicOffset start (v e)).val < s)) && (edgeColor c (u e) (v e) == 1)) =
      cutXor ((List.finRange s).flatMap fun i =>
        (List.finRange t).map fun j => edgeColor c (intervalLeft s t start i) (intervalRight s t start j)) (· == 1)) :
    ¬ ValidKst s t c := by
  intro hc
  have he : s * t % 2 = 0 := by
    rw [Nat.mul_mod]
    simp [even_t]
  have odd_n : (s+t) % 2 = 1 := by omega
  apply cyclic_family_obstruction (show s ≤ s+t by omega) odd_s odd_n edges u v
    (fun e => edgeColor c (u e) (v e) == 1)
  intro start
  rw [hencode start]
  exact valid_cyclic_cut s t c hc he start
#print axioms no_valid_given_edge_encoding


theorem symmetric_square_xor_zero {α : Type} (xs : List α) (w : α → α → Bool)
    (diag : ∀ x, w x x = false) (sym : ∀ x y, w x y = w y x) :
    cutXor xs (fun i => cutXor xs (w i)) = false := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [cutXor_cons]
    rw [crossing_xor]
    have hrow : cutXor xs (fun x => w x a) = cutXor xs (w a) := by
      congr 1
      funext x
      exact sym x a
    rw [hrow, ih, diag]
    cases cutXor xs (w a) <;> rfl
#print axioms symmetric_square_xor_zero


theorem cutXor_perm {α : Type} {xs ys : List α} (h : List.Perm xs ys) (f : α → Bool) :
    cutXor xs f = cutXor ys f := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [cutXor_cons, ih]
  | swap x y xs =>
    simp only [cutXor_cons]
    cases f x <;> cases f y <;> cases cutXor xs f <;> rfl
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

theorem cutXor_append {α : Type} (xs ys : List α) (f : α → Bool) :
    cutXor (xs ++ ys) f = (cutXor xs f ^^ cutXor ys f) := by
  induction xs with
  | nil => simp [cutXor]
  | cons x xs ih =>
    simp only [List.cons_append, cutXor_cons, ih]
    cases f x <;> cases cutXor xs f <;> cases cutXor ys f <;> rfl

/-- Degree parity across the first part equals the crossing parity. -/
theorem symmetric_cut_degree {α : Type} (xs ys all : List α) (w : α → α → Bool)
    (hp : List.Perm all (xs ++ ys))
    (diag : ∀ x, w x x = false) (sym : ∀ x y, w x y = w y x) :
    cutXor xs (fun x => cutXor all (w x)) =
      cutXor xs (fun x => cutXor ys (w x)) := by
  have hpoint (x : α) : cutXor all (w x) = (cutXor xs (w x) ^^ cutXor ys (w x)) := by
    rw [cutXor_perm hp, cutXor_append]
  have hfunc : (fun x => cutXor all (w x)) =
      (fun x => cutXor xs (w x) ^^ cutXor ys (w x)) := by
    funext x
    exact hpoint x
  rw [hfunc, crossing_xor, symmetric_square_xor_zero xs w diag sym]
  cases cutXor xs (fun x => cutXor ys (w x)) <;> rfl
#print axioms symmetric_cut_degree

#print axioms cyclicPart_mem_iff
#print axioms cyclicOffset_spec

#print axioms cyclicPart_injective
#print axioms validKst_restrict
#print axioms odd_binary_color
#print axioms count_parity
#print axioms valid_copy_color1

#print axioms crossing_xor
#print axioms even_edge_incidence
#print axioms crossing_double_count
#print axioms parity_obstruction

end OddRamsey
