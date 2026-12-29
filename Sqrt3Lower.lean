import Spec
import GeneralR2Kst
namespace OddRamsey.Sqrt3

/- Lean core has no Nat.choose. This is Pascal's standard binomial coefficient,
   including choose n 0 = 1 and choose 0 (k+1) = 0. -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [choose, ih, Nat.add_comm]

theorem choose_two_succ (n : Nat) : choose (n+1) 2 = n + choose n 2 := by
  simp [choose, choose_one]

theorem choose_three_succ (n : Nat) : choose (n+1) 3 = choose n 2 + choose n 3 := by
  simp [choose]

theorem choose_two_twice (n : Nat) : 2 * choose n 2 = n * (n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [choose_two_succ]
    cases n with
    | zero => rfl
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul] at *
      omega

def g (m d : Nat) : Nat := choose d 2 * (m-d) + choose d 3

theorem g_succ (m d : Nat) (h : d+1 ≤ m) :
    g m (d+1) = g m d + d * (m-d-1) := by
  have hsub : m-d = (m-(d+1))+1 := by omega
  simp only [g, choose_two_succ, choose_three_succ]
  rw [hsub]
  simp only [Nat.add_sub_cancel]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one] at *
  omega

theorem balancing (m a b : Nat) (hab : b+2 ≤ a) (hm : a+b ≤ m) :
    g m (a-1) + g m (b+1) ≤ g m a + g m b := by
  have ha : a-1+1 = a := by omega
  have hga := g_succ m (a-1) (by omega)
  have hgb := g_succ m b (by omega)
  rw [ha] at hga
  have hsub : m - (a-1) - 1 = m-a := by omega
  rw [hsub] at hga
  let x := a-1-b
  let y := m-a-b
  have h1 : a-1 = b+x := by dsimp [x]; omega
  have h2 : m-a = b+y := by dsimp [y]; omega
  have h3 : m-b-1 = b+x+y := by dsimp [x,y]; omega
  have hmuls : b * (m-b-1) + x*y = (a-1)*(m-a) := by
    rw [h1,h2,h3]
    simp only [Nat.mul_add, Nat.add_mul]
    rw [Nat.mul_comm x b]
    omega
  omega

/-- The finite-difference formula, with natural-number subtraction. -/
theorem g_difference (m d : Nat) (h : d + 1 ≤ m) :
    g m (d+1) - g m d = d * (m-d-1) := by
  rw [g_succ m d h]
  omega

/-- The balanced value for m = n-1 and r classes. -/
def balancedValue (n r : Nat) : Nat :=
  let m := n - 1
  let q := m / r
  let rem := m % r
  (r - rem) * g m q + rem * g m (q+1)

/-- The exact finite bound requested, stated separately from any proof. -/
def FiniteLowerBound : Prop :=
  ∀ (n r : Nat) (c : Fin n → Fin n → Fin r),
    OddRamsey.Valid c → n * balancedValue n r ≤ (r+2) * choose n 3


private theorem sum_append_nat (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.sum_cons, ih, Nat.add_assoc]

theorem balancing_list (m a b : Nat) (before middle after : List Nat)
    (hab : b+2 ≤ a) (hm : a+b ≤ m) :
    (((before ++ [a-1] ++ middle ++ [b+1] ++ after).map (g m)).sum) ≤
      (((before ++ [a] ++ middle ++ [b] ++ after).map (g m)).sum) := by
  have h := balancing m a b hab hm
  simp only [List.map_append, List.map_cons, List.map_nil, sum_append_nat,
    List.sum_cons, List.sum_nil, Nat.add_zero]
  omega


theorem smoothing_squares (a b : Nat) (h : b+2 ≤ a) :
    (a-1)*(a-1) + (b+1)*(b+1) < a*a + b*b := by
  let k := a - (b+2)
  have ha : a = b+2+k := by dsimp [k]; omega
  rw [ha]
  have ha1 : b+2+k-1 = b+1+k := by omega
  rw [ha1]
  simp only [Nat.add_mul, Nat.mul_add]
  omega


private theorem sum_append_smooth (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.sum_cons, ih, Nat.add_assoc]

theorem balancing_list_preserves (a b : Nat) (before middle after : List Nat)
    (hab : b+2 ≤ a) :
    let old := before ++ [a] ++ middle ++ [b] ++ after
    let new := before ++ [a-1] ++ middle ++ [b+1] ++ after
    new.length = old.length ∧ new.sum = old.sum ∧
    (new.map (fun x => x*x)).sum < (old.map (fun x => x*x)).sum := by
  have hp := smoothing_squares a b hab
  simp only [List.length_append, List.length_cons, List.length_nil, List.map_append,
    List.map_cons, List.map_nil, sum_append_smooth, List.sum_cons, List.sum_nil]
  constructor
  · trivial
  constructor <;> omega

private theorem perm_sum {xs ys : List Nat} (h : List.Perm xs ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [List.sum_cons, ih]
  | swap x y xs => simp [List.sum_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

theorem smoothing_step (ds : List Nat) (m a b : Nat)
    (hsum : ds.sum = m) (ha : a ∈ ds) (hb : b ∈ ds) (hab : b+2 ≤ a) :
    ∃ es : List Nat, es.length = ds.length ∧ es.sum = m ∧
      (es.map (fun x => x*x)).sum < (ds.map (fun x => x*x)).sum ∧
      (es.map (g m)).sum ≤ (ds.map (g m)).sum := by
  have hne : b ≠ a := by omega
  have hb' : b ∈ ds.erase a := (List.mem_erase_of_ne hne).mpr hb
  let rest := (ds.erase a).erase b
  have hp : List.Perm ds (a :: b :: rest) := by
    exact (List.perm_cons_erase ha).trans ((List.perm_cons_erase hb').cons a)
  have hlen := hp.length_eq
  have hsum' := perm_sum hp
  have hpot := perm_sum (hp.map (fun x => x*x))
  have hobj := perm_sum (hp.map (g m))
  have hm : a+b ≤ m := by simp only [List.sum_cons] at hsum'; omega
  have hl := balancing_list_preserves a b [] [] rest hab
  have ho := balancing_list m a b [] [] rest hab hm
  refine ⟨(a-1) :: (b+1) :: rest, ?_, ?_, ?_, ?_⟩
  · simpa using hl.1.trans hlen.symm
  · have h := hl.2.1
    simpa [List.sum_cons] using h.trans (hsum'.symm.trans hsum)
  · have h := hl.2.2
    simpa [List.map_cons, List.sum_cons, hpot] using h
  · simpa [List.map_cons, List.sum_cons, hobj] using ho


def IsBalanced (ds : List Nat) : Prop :=
  ∀ a ∈ ds, ∀ b ∈ ds, a ≤ b+1

theorem exists_balanced_smoothing (m : Nat) (ds : List Nat) (hsum : ds.sum = m) :
    ∃ es : List Nat, es.length = ds.length ∧ es.sum = m ∧ IsBalanced es ∧
      (es.map (g m)).sum ≤ (ds.map (g m)).sum := by
  classical
  let potential := fun xs : List Nat => (xs.map (fun x => x*x)).sum
  have main : ∀ k : Nat, ∀ xs : List Nat, potential xs = k → xs.sum = m →
      ∃ es : List Nat, es.length = xs.length ∧ es.sum = m ∧ IsBalanced es ∧
        (es.map (g m)).sum ≤ (xs.map (g m)).sum := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro xs hk hx
      by_cases hb : IsBalanced xs
      · exact ⟨xs, rfl, hx, hb, Nat.le_refl _⟩
      · simp only [IsBalanced, Classical.not_forall, Classical.not_imp, Nat.not_le] at hb
        obtain ⟨a, ha, b, hb, hab⟩ := hb
        obtain ⟨ys, hlen, hsum, hpot, hobj⟩ := smoothing_step xs m a b hx ha hb (by omega)
        have hlt : potential ys < k := by dsimp [potential] at *; omega
        obtain ⟨es, elen, esum, ebal, eobj⟩ := ih (potential ys) hlt ys rfl hsum
        exact ⟨es, elen.trans hlen, esum, ebal, Nat.le_trans eobj hobj⟩
  exact main (potential ds) ds rfl hsum
#print axioms exists_balanced_smoothing
#print axioms smoothing_step

#print axioms balancing_list_preserves
#print axioms smoothing_squares

#print axioms balancing_list

#print axioms choose_two_twice
#print axioms g_difference
#print axioms balancing



theorem list_two_values (xs : List Nat) (p : Nat) (f : Nat → Nat)
    (h : ∀ x ∈ xs, x = p ∨ x = p+1) :
    let k := (xs.filter (fun x => x == p+1)).length
    k ≤ xs.length ∧ xs.sum = xs.length*p+k ∧
    (xs.map f).sum = (xs.length-k)*f p+k*f (p+1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ x ∈ xs, x = p ∨ x = p+1 := by
      intro x hm; exact h x (by simp [hm])
    have hi := ih ht
    dsimp only at hi ⊢
    rcases hx with hx | hx
    · subst x
      simp only [List.filter_cons, beq_iff_eq, Nat.ne_of_lt (Nat.lt_succ_self p),
        Bool.false_eq_true, ↓reduceIte, List.length_cons, List.sum_cons, List.map_cons,
        Nat.succ_mul] at *
      have he : xs.length + 1 - (List.filter (fun x => x == p+1) xs).length =
          (xs.length - (List.filter (fun x => x == p+1) xs).length) + 1 := by omega
      rw [he, Nat.add_mul]
      omega
    · subst x
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.length_cons,
        List.sum_cons, List.map_cons, Nat.succ_mul] at *
      have he : xs.length + 1 - ((List.filter (fun x => x == p+1) xs).length + 1) =
          xs.length - (List.filter (fun x => x == p+1) xs).length := by omega
      rw [he]
      omega

theorem filter_length_lt_of_mem (xs : List Nat) (p : Nat) (hp : p ∈ xs) :
    (xs.filter (fun x => x == p+1)).length < xs.length := by
  induction xs with
  | nil => simp at hp
  | cons x xs ih =>
    simp only [List.mem_cons] at hp
    rcases hp with hx | ht
    · subst x
      simp only [List.filter_cons, beq_iff_eq, Nat.ne_of_lt (Nat.lt_succ_self p),
        Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have := List.length_filter_le (fun x => x == p+1) xs
      omega
    · have hh := ih ht
      by_cases hhx : (x == p+1) = true
      · simp only [List.filter_cons, hhx, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      · simp only [List.filter_cons, hhx, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega

theorem balanced_objective (xs : List Nat) (m : Nat)
    (hs : xs.sum = m) (hb : IsBalanced xs) :
    (xs.map (g m)).sum = balancedValue (m+1) xs.length := by
  by_cases hnil : xs = []
  · subst xs
    have : m = 0 := by simpa using hs.symm
    subst m
    simp [balancedValue]
  · have hn : xs.length > 0 := by
      have hh : xs.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hnil
      omega
    have hx : ∃ x, x ∈ xs := by
      cases xs with
      | nil => contradiction
      | cons x xs => exact ⟨x, by simp⟩
    obtain ⟨x, hx⟩ := hx
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (List.isSome_min?_of_mem hx)
    have hp' := List.min?_eq_some_iff'.mp hp
    have hvals : ∀ x ∈ xs, x = p ∨ x = p+1 := by
      intro x hx
      have h1 := hp'.2 x hx
      have h2 := hb x hx p hp'.1
      omega
    have hc := list_two_values xs p (g m) hvals
    have hk := filter_length_lt_of_mem xs p hp'.1
    have hdiv : m / xs.length = p := by
      apply Nat.div_eq_of_lt_le
      · rw [Nat.mul_comm p xs.length]
        omega
      · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p xs.length]
        omega
    have hmod : m % xs.length = (xs.filter (fun x => x == p+1)).length := by
      have hm : m = (xs.filter (fun x => x == p+1)).length + xs.length*p := by omega
      rw [hm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
    simp only [balancedValue, Nat.add_sub_cancel]
    rw [hdiv, hmod]
    exact hc.2.2

theorem balanced_minimum (n : Nat) (ds : List Nat) (hs : ds.sum = n-1) :
    balancedValue n ds.length ≤ (ds.map (g (n-1))).sum := by
  obtain ⟨es, hlen, hsum, hbal, hobj⟩ := exists_balanced_smoothing (n-1) ds hs
  have he := balanced_objective es (n-1) hsum hbal
  have hn : (n-1)+1 = n ∨ n = 0 := by omega
  rcases hn with hn | rfl
  · rw [hn, hlen] at he
    omega
  · simp [balancedValue, g, choose]
#print axioms balanced_minimum



def columnParity {n r : Nat} (c : Fin n → Fin n → Fin r)
    (a : Fin 3 → Fin n) (v : Fin n) (k : Fin r) : Bool :=
  cutXor (List.finRange 3) (fun i => edgeColor c (a i) v == k)

def singleSignature {n r : Nat} (c : Fin n → Fin n → Fin r)
    (a : Fin 3 → Fin n) (v : Fin n) (k : Fin r) : Prop :=
  ∀ l : Fin r, columnParity c a v l = (l == k)

theorem cutXor_append {α : Type} (xs ys : List α) (f : α → Bool) :
    cutXor (xs ++ ys) f = (cutXor xs f ^^ cutXor ys f) := by
  induction xs with
  | nil => simp [cutXor]
  | cons x xs ih =>
    simp only [List.cons_append, cutXor_cons, ih]
    cases f x <;> cases cutXor xs f <;> cases cutXor ys f <;> rfl

theorem cutXor_map {α β : Type} (xs : List α) (g : α → β) (f : β → Bool) :
    cutXor (xs.map g) f = cutXor xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, cutXor_cons, ih]

theorem cutXor_flatMap {α β : Type} (xs : List α) (g : α → List β) (f : β → Bool) :
    cutXor (xs.flatMap g) f = cutXor xs (fun x => cutXor (g x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, cutXor_append, cutXor_cons, ih]

theorem oddcopy_column_parity {n r : Nat} (c : Fin n → Fin n → Fin r)
    (a : Fin 3 → Fin n) (b : Fin 4 → Fin n) (h : OddCopy c a b) :
    ∃ k : Fin r, cutXor (List.finRange 4) (fun j => columnParity c a (b j) k) = true := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  unfold columnParity
  rw [← crossing_double_count]
  have hc := count_parity ((List.finRange 3).flatMap fun i =>
    (List.finRange 4).map fun j => edgeColor c (a i) (b j)) (· == k)
  rw [hk] at hc
  simp only [decide_true] at hc
  rw [cutXor_flatMap] at hc
  simp only [cutXor_map] at hc
  exact hc

theorem valid_no_two_signature_pairs {n r : Nat} (c : Fin n → Fin n → Fin r)
    (h : Valid c) (a : Fin 3 → Fin n) (b : Fin 4 → Fin n)
    (ha : ∀ i j, a i = a j → i = j)
    (hb : ∀ i j, b i = b j → i = j)
    (hab : ∀ i j, a i ≠ b j)
    (p q : Fin r)
    (h0 : singleSignature c a (b 0) p)
    (h1 : singleSignature c a (b 1) p)
    (h2 : singleSignature c a (b 2) q)
    (h3 : singleSignature c a (b 3) q) : False := by
  obtain ⟨k, hk⟩ := oddcopy_column_parity c a b (h a b ha hb hab)
  change (columnParity c a (b 0) k ^^ (columnParity c a (b 1) k ^^
    (columnParity c a (b 2) k ^^ (columnParity c a (b 3) k ^^ false)))) = true at hk
  simp only [singleSignature] at h0 h1 h2 h3
  rw [h0 k, h1 k, h2 k, h3 k] at hk
  cases hp : (k == p) <;> cases hq : (k == q) <;> simp [hp, hq] at hk
#print axioms valid_no_two_signature_pairs



theorem nodup_subset_length {α : Type} [DecidableEq α] (xs ys : List α)
    (hn : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have hn' := List.nodup_cons.mp hn
    have hx : x ∈ ys := hsub x (by simp)
    have hs : ∀ y ∈ xs, y ∈ ys.erase x := by
      intro y hy
      apply (List.mem_erase_of_ne ?_).mpr (hsub y (by simp [hy]))
      intro e; subst y; exact hn'.1 hy
    have hi := ih (ys.erase x) hn'.2 hs
    have hl := List.length_erase_of_mem hx
    have hpos : 0 < ys.length := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

theorem nodup_fin_length {r : Nat} (xs : List (Fin r)) (hn : xs.Nodup) : xs.length ≤ r := by
  have hs : ∀ x ∈ xs, x ∈ List.finRange r := by
    intro x hx
    simp [List.finRange, List.mem_ofFn]
  have h := nodup_subset_length xs (List.finRange r) hn hs
  simpa using h
theorem map_nodup_of_inj_on {α β : Type} (xs : List α) (f : α → β)
    (hn : xs.Nodup)
    (hi : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hn' := List.nodup_cons.mp hn
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
      have eq := hi x (by simp) y (by simp [hy]) he.symm
      subst y
      exact hn'.1 hy
    · apply ih hn'.2
      intro a ha b hb eq
      exact hi a (by simp [ha]) b (by simp [hb]) eq

theorem pigeonhole_pair {α : Type} {r : Nat} (xs : List α) (f : α → Fin r)
    (hn : xs.Nodup) (hl : r < xs.length) :
    ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y ∧ f x = f y := by
  classical
  apply Classical.byContradiction
  intro h
  have hi : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y := by
    intro x hx y hy eq
    apply Classical.byContradiction
    intro hne
    exact h ⟨x, hx, y, hy, hne, eq⟩
  have hn' := map_nodup_of_inj_on xs f hn hi
  have hh := nodup_fin_length (xs.map f) hn'
  simp at hh
  omega
theorem two_disjoint_pairs {α : Type} [DecidableEq α] {r : Nat}
    (xs : List α) (f : α → Fin r) (hn : xs.Nodup) (hl : r+2 < xs.length) :
    ∃ x ∈ xs, ∃ y ∈ xs, ∃ z ∈ xs, ∃ w ∈ xs,
      x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w ∧
      f x = f y ∧ f z = f w := by
  obtain ⟨x, hx, y, hy, hxy, hfx⟩ := pigeonhole_pair xs f hn (by omega)
  have hy' : y ∈ xs.erase x := (List.mem_erase_of_ne (Ne.symm hxy)).mpr hy
  let rest := (xs.erase x).erase y
  have hrest : rest.Nodup := (hn.erase x).erase y
  have hlenx := List.length_erase_of_mem hx
  have hleny := List.length_erase_of_mem hy'
  have hlen : r < rest.length := by dsimp [rest]; omega
  obtain ⟨z, hz, w, hw, hzw, hfw⟩ := pigeonhole_pair rest f hrest hlen
  have hz' : z ∈ xs.erase x := List.mem_of_mem_erase hz
  have hw' : w ∈ xs.erase x := List.mem_of_mem_erase hw
  have hzx : x ≠ z := by intro he; subst z; exact hn.not_mem_erase hz'
  have hwx : x ≠ w := by intro he; subst w; exact hn.not_mem_erase hw'
  have hzy : y ≠ z := by intro he; subst z; exact (hn.erase x).not_mem_erase hz
  have hwy : y ≠ w := by intro he; subst w; exact (hn.erase x).not_mem_erase hw
  exact ⟨x, hx, y, hy, z, List.mem_of_mem_erase hz', w, List.mem_of_mem_erase hw',
    hxy, hzx, hwx, hzy, hwy, hzw, hfx, hfw⟩
#print axioms two_disjoint_pairs



def four {n : Nat} (x y z w : Fin n) (i : Fin 4) : Fin n :=
  if i = 0 then x else if i = 1 then y else if i = 2 then z else w

theorem four_inj {n : Nat} (x y z w : Fin n)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    ∀ i j, four x y z w i = four x y z w j → i = j := by
  intro i j
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    have := i.isLt
    have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
    rcases this with h | h | h | h <;> simp [Fin.ext_iff, h] <;> omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
    have := j.isLt
    have : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
    rcases this with h | h | h | h <;> simp [Fin.ext_iff, h] <;> omega
  rcases hi with rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl <;>
    simp [four, hxy, hxz, hxw, hyz, hyw, hzw, Ne.symm hxy, Ne.symm hxz,
      Ne.symm hxw, Ne.symm hyz, Ne.symm hyw, Ne.symm hzw]

theorem signature_cap_list {n r : Nat} (c : Fin n → Fin n → Fin r) (h : Valid c)
    (a : Fin 3 → Fin n) (ha : ∀ i j, a i = a j → i = j)
    (xs : List (Fin n)) (hn : xs.Nodup)
    (hdisj : ∀ v ∈ xs, ∀ i, a i ≠ v)
    (hsig : ∀ v ∈ xs, ∃ k, singleSignature c a v k) : xs.length ≤ r+2 := by
  classical
  let f : Fin n → Fin r := fun v =>
    if hv : ∃ k, singleSignature c a v k then Classical.choose hv else c v v
  have hf : ∀ v ∈ xs, singleSignature c a v (f v) := by
    intro v hv
    have hv' := hsig v hv
    simp only [f, dif_pos hv']
    exact Classical.choose_spec hv'
  apply Nat.le_of_not_gt
  intro hl
  obtain ⟨x, hx, y, hy, z, hz, w, hw, hxy, hxz, hxw, hyz, hyw, hzw, hfx, hfz⟩ :=
    two_disjoint_pairs xs f hn hl
  let b := four x y z w
  have hbi : ∀ i j, b i = b j → i = j := four_inj x y z w hxy hxz hxw hyz hyw hzw
  have hbd : ∀ i j, a i ≠ b j := by
    intro i j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
      have := j.isLt
      have : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
      rcases this with h | h | h | h <;> simp [Fin.ext_iff, h] <;> omega
    rcases hj with rfl | rfl | rfl | rfl
    · exact hdisj x hx i
    · exact hdisj y hy i
    · exact hdisj z hz i
    · exact hdisj w hw i
  apply valid_no_two_signature_pairs c h a b ha hbi hbd (f x) (f z)
  · exact hf x hx
  · simpa [b, four, ← hfx] using hf y hy
  · exact hf z hz
  · simpa [b, four, ← hfz] using hf w hw
#print axioms signature_cap_list



private theorem nodup_finRange' (n : Nat) : (List.finRange n).Nodup := by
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

noncomputable def signatureVertices {n r : Nat} (c : Fin n → Fin n → Fin r)
    (a : Fin 3 → Fin n) : List (Fin n) := by
  classical
  exact (List.finRange n).filter (fun v => decide ((∀ i, a i ≠ v) ∧
    ∃ k, singleSignature c a v k))

theorem signature_cap {n r : Nat} (c : Fin n → Fin n → Fin r) (h : Valid c)
    (a : Fin 3 → Fin n) (ha : ∀ i j, a i = a j → i = j) :
    (signatureVertices c a).length ≤ r+2 := by
  classical
  apply signature_cap_list c h a ha (signatureVertices c a)
  · exact (nodup_finRange' n).filter _
  · intro v hv i
    have hp : (∀ i, a i ≠ v) ∧ ∃ k, singleSignature c a v k := by
      simpa [signatureVertices] using (List.mem_filter.mp hv).2
    exact hp.1 i
  · intro v hv
    have hp : (∀ i, a i ≠ v) ∧ ∃ k, singleSignature c a v k := by
      simpa [signatureVertices] using (List.mem_filter.mp hv).2
    exact hp.2
#print axioms signature_cap



theorem sum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map (fun x => (ys.map (f x)).sum)).sum =
    (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa only [List.map_nil, List.map_cons, List.sum_nil, List.sum_cons, Nat.zero_add] using ih
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [sum_map_add]
    simp only [ih]

theorem filter_length_sum {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length = (xs.map (fun x => if p x then 1 else 0)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> simp [hp, ih, Nat.add_comm]

theorem double_count {α β : Type} (xs : List α) (ys : List β) (p : α → β → Bool) :
    (xs.map (fun x => (ys.filter (p x)).length)).sum =
    (ys.map (fun y => (xs.filter (fun x => p x y)).length)).sum := by
  simp only [filter_length_sum]
  exact sum_swap xs ys (fun x y => if p x y then 1 else 0)
#print axioms double_count



def selections {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, x::xs => (selections k xs).map (x::·) ++ selections (k+1) xs

theorem selections_length {α : Type} (xs : List α) (k : Nat) :
    (selections k xs).length = choose xs.length k := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [selections, List.length_append, List.length_map,
       List.length_cons, ih, choose]

theorem selections_mem_iff {α : Type} (xs ys : List α) (k : Nat) :
    ys ∈ selections k xs ↔ ys.Sublist xs ∧ ys.length = k := by
  induction xs generalizing ys k with
  | nil =>
    cases k <;> cases ys <;> simp [selections]
  | cons x xs ih =>
    cases k with
    | zero => cases ys <;> simp [selections]
    | succ k =>
      simp only [selections, List.mem_append, List.mem_map]
      constructor
      · intro h
        rcases h with ⟨zs, hz, rfl⟩ | h
        · obtain ⟨hsub, hlen⟩ := (ih zs k).mp hz
          exact ⟨hsub.cons₂ x, by simp [hlen]⟩
        · obtain ⟨hsub, hlen⟩ := (ih ys (k+1)).mp h
          exact ⟨hsub.cons x, hlen⟩
      · intro ⟨hs, hl⟩
        cases hs with
        | cons _ hs => exact Or.inr ((ih ys (k+1)).mpr ⟨hs, hl⟩)
        | cons₂ _ hs =>
          rename_i zs
          apply Or.inl
          refine ⟨zs, (ih zs k).mpr ⟨hs, ?_⟩, rfl⟩
          simp only [List.length_cons] at hl
          omega

theorem selections_nodup {α : Type} (xs : List α) (hn : xs.Nodup) (k : Nat) :
    (selections k xs).Nodup := by
  induction xs generalizing k with
  | nil => cases k <;> simp [selections]
  | cons x xs ih =>
    have hn' := List.nodup_cons.mp hn
    cases k with
    | zero => simp [selections]
    | succ k =>
      simp only [selections]
      apply List.pairwise_append.mpr
      refine ⟨?_, ih hn'.2 (k+1), ?_⟩
      · rw [List.pairwise_map]
        exact (ih hn'.2 k).imp (by
          intro a b h eq
          exact h (List.cons.inj eq).2)
      · intro a ha b hb eq
        obtain ⟨ys, hy, rfl⟩ := List.mem_map.mp ha
        subst b
        have hs := (selections_mem_iff xs (x::ys) (k+1)).mp hb
        have hx : x ∈ xs := hs.1.subset (by simp)
        exact hn'.1 hx

def increasingTriples (n : Nat) : List (List (Fin n)) := selections 3 (List.finRange n)

theorem increasingTriples_length (n : Nat) :
    (increasingTriples n).length = choose n 3 := by
  simp [increasingTriples, selections_length]
theorem finRange_increasing (n : Nat) :
    (List.finRange n).Pairwise (fun x y => x.val < y.val) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ]
    apply List.Pairwise.cons
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      simp [Fin.succ]
    · rw [List.pairwise_map]
      exact ih.imp (by intro a b h; simpa [Fin.succ] using h)

theorem increasingTriples_spec {n : Nat} {xs : List (Fin n)}
    (h : xs ∈ increasingTriples n) : xs.length = 3 ∧
      xs.Pairwise (fun x y => x.val < y.val) := by
  have hs := (selections_mem_iff _ _ _).mp h
  exact ⟨hs.2, (finRange_increasing n).sublist hs.1⟩

theorem increasingTriples_nodup (n : Nat) : (increasingTriples n).Nodup :=
  selections_nodup _ ((finRange_increasing n).imp (by
    intro a b h eq; subst b; omega)) 3
#print axioms increasingTriples_length



theorem sum_le_of_pointwise {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x (by simp)
    have ht := ih (by intro y hy; exact h y (by simp [hy]))
    omega

theorem sum_const {α : Type} (xs : List α) (k : Nat) :
    (xs.map (fun _ => k)).sum = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]; omega

theorem double_count_bound {α β : Type} (xs : List α) (ys : List β)
    (p : α → β → Bool) (lower upper : Nat)
    (hlo : ∀ x ∈ xs, lower ≤ (ys.filter (p x)).length)
    (hhi : ∀ y ∈ ys, (xs.filter (fun x => p x y)).length ≤ upper) :
    xs.length * lower ≤ ys.length * upper := by
  have hl := sum_le_of_pointwise xs (fun _ => lower) (fun x => (ys.filter (p x)).length) hlo
  have hh := sum_le_of_pointwise ys (fun y => (xs.filter (fun x => p x y)).length) (fun _ => upper) hhi
  rw [sum_const] at hl hh
  rw [double_count] at hl
  exact Nat.le_trans hl hh
#print axioms double_count_bound



theorem increasing_subset_sublist {n : Nat} (xs ys : List (Fin n))
    (hx : xs.Pairwise (fun a b => a.val < b.val))
    (hy : ys.Pairwise (fun a b => a.val < b.val))
    (hsub : ∀ x ∈ xs, x ∈ ys) : xs.Sublist ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => exact .slnil
    | cons a as => have := hsub a (by simp); simp at this
  | cons y ys ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      have hx' := List.pairwise_cons.mp hx
      have hy' := List.pairwise_cons.mp hy
      by_cases he : x = y
      · subst y
        apply List.Sublist.cons₂
        apply ih xs hx'.2 hy'.2
        intro a ha
        have ham := hsub a (by simp [ha])
        simp only [List.mem_cons] at ham
        rcases ham with he | hm
        · subst a
          have hh := hx'.1 x ha
          omega
        · exact hm
      · apply List.Sublist.cons
        apply ih (x::xs) hx hy'.2
        intro a ha
        have ham := hsub a ha
        simp only [List.mem_cons] at ham
        rcases ham with heq | hm
        · subst a
          simp only [List.mem_cons] at ha
          rcases ha with hyx | hyxs
          · exact False.elim (he hyx.symm)
          · have hxy := hx'.1 y hyxs
            have hxm : x ∈ ys := by
              have hv := hsub x (by simp)
              simp only [List.mem_cons] at hv
              exact hv.resolve_left he
            have hyx := hy'.1 x hxm
            omega
        · exact hm

theorem increasingTriples_complete {n : Nat} {xs : List (Fin n)}
    (hl : xs.length = 3) (hs : xs.Pairwise (fun x y => x.val < y.val)) :
    xs ∈ increasingTriples n := by
  apply (selections_mem_iff _ _ _).mpr
  constructor
  · apply increasing_subset_sublist xs (List.finRange n) hs (finRange_increasing n)
    intro x hx
    simp [List.finRange, List.mem_ofFn]
  · exact hl
#print axioms increasingTriples_complete



def Triples (n : Nat) := {xs : List (Fin n) // xs ∈ increasingTriples n}

def tripleList (n : Nat) : List (Triples n) := (increasingTriples n).attach

def tripleVertex {n : Nat} (s : Triples n) (i : Fin 3) : Fin n :=
  s.val.get ⟨i.val, by have hl := (increasingTriples_spec s.property).1; omega⟩

theorem tripleVertex_inj {n : Nat} (s : Triples n) :
    ∀ i j, tripleVertex s i = tripleVertex s j → i = j := by
  intro i j h
  have hs := (increasingTriples_spec s.property).2
  have hh := List.pairwise_iff_getElem.mp hs
  have hi : i.val < s.val.length := by have := (increasingTriples_spec s.property).1; omega
  have hj : j.val < s.val.length := by have := (increasingTriples_spec s.property).1; omega
  apply Fin.ext
  apply Classical.byContradiction
  intro hn
  have hv : s.val[i.val]'hi = s.val[j.val]'hj := h
  by_cases hlt : i.val < j.val
  · have hh' := hh i.val j.val hi hj hlt
    rw [hv] at hh'
    omega
  · have hh' := hh j.val i.val hj hi (by omega)
    rw [hv] at hh'
    omega

noncomputable def incidence {n r : Nat} (c : Fin n → Fin n → Fin r)
    (v : Fin n) (s : Triples n) : Bool := by
  classical
  exact decide ((∀ i, tripleVertex s i ≠ v) ∧ ∃ k, singleSignature c (tripleVertex s) v k)

theorem incidence_cap {n r : Nat} (c : Fin n → Fin n → Fin r) (h : Valid c)
    (s : Triples n) :
    ((List.finRange n).filter (fun v => incidence c v s)).length ≤ r+2 := by
  have hc := signature_cap c h (tripleVertex s) (tripleVertex_inj s)
  simpa [signatureVertices, incidence] using hc

theorem incidence_length (n : Nat) : (tripleList n).length = choose n 3 := by
  rw [tripleList, List.length_attach, increasingTriples_length]

-- This is the arithmetic end of the desired proof; the local neighborhood
-- bound remains an explicit premise of this intermediate theorem.
theorem finite_bound_of_local {n r : Nat} (c : Fin n → Fin n → Fin r) (h : Valid c)
    (hloc : ∀ v : Fin n, balancedValue n r ≤
      ((tripleList n).filter (incidence c v)).length) :
    n * balancedValue n r ≤ (r+2) * choose n 3 := by
  have hh := double_count_bound (List.finRange n) (tripleList n) (incidence c)
    (balancedValue n r) (r+2)
    (by intro v hv; exact hloc v)
    (by intro s hs; exact incidence_cap c h s)
  simpa [incidence_length, Nat.mul_comm] using hh
#print axioms incidence_cap
#print axioms finite_bound_of_local



theorem triple_parity_iff_repeat {r : Nat} (x y z : Fin r) :
    (∃ k, ∀ l : Fin r, ((x == l) ^^ ((y == l) ^^ ((z == l) ^^ false))) = (l == k)) ↔
      x = y ∨ x = z ∨ y = z := by
  classical
  have symm (a b : Fin r) : (a == b) = (b == a) := by
    by_cases e : a = b
    · subst b; rfl
    · have e1 := beq_eq_false_iff_ne.mpr e
      have e2 := beq_eq_false_iff_ne.mpr (Ne.symm e)
      rw [e1, e2]
  by_cases hxy : x = y
  · subst y
    constructor
    · intro h; exact Or.inl rfl
    · intro h; refine ⟨z, ?_⟩; intro l
      rw [symm l z]
      cases hx : (x == l) <;> cases hz : (z == l) <;> simp only [hx, hz, Bool.xor_false] <;> rfl
  · by_cases hxz : x = z
    · subst z
      constructor
      · intro h; exact Or.inr (Or.inl rfl)
      · intro h; refine ⟨y, ?_⟩; intro l
        rw [symm l y]
        cases hx : (x == l) <;> cases hy : (y == l) <;> simp only [hx, hy, Bool.xor_false] <;> rfl
    · by_cases hyz : y = z
      · subst z
        constructor
        · intro h; exact Or.inr (Or.inr rfl)
        · intro h; refine ⟨x, ?_⟩; intro l
          rw [symm l x]
          cases hx : (x == l) <;> cases hy : (y == l) <;> simp only [hx, hy, Bool.xor_false] <;> rfl
      · constructor
        · intro ⟨k, hk⟩
          have hx := hk x
          have hy := hk y
          have hyx := beq_eq_false_iff_ne.mpr (Ne.symm hxy)
          have hzx := beq_eq_false_iff_ne.mpr (Ne.symm hxz)
          have hxyb := beq_eq_false_iff_ne.mpr hxy
          have hzy := beq_eq_false_iff_ne.mpr (Ne.symm hyz)
          have hxk : (x == k) = true := by
            simpa only [beq_self_eq_true, hyx, hzx, Bool.xor_false] using hx.symm
          have hyk : (y == k) = true := by
            simpa only [beq_self_eq_true, hxyb, hzy, Bool.xor_false] using hy.symm
          have hxk' : x = k := beq_iff_eq.mp hxk
          have hyk' : y = k := beq_iff_eq.mp hyk
          exact False.elim (hxy (hxk'.trans hyk'.symm))
        · intro hh
          rcases hh with hh | hh | hh <;> contradiction

theorem singleton_signature_iff_repeat {n r : Nat} (c : Fin n → Fin n → Fin r)
    (a : Fin 3 → Fin n) (v : Fin n) :
    (∃ k, singleSignature c a v k) ↔
      edgeColor c (a 0) v = edgeColor c (a 1) v ∨
      edgeColor c (a 0) v = edgeColor c (a 2) v ∨
      edgeColor c (a 1) v = edgeColor c (a 2) v := by
  change (∃ k, ∀ l : Fin r, ((edgeColor c (a 0) v == l) ^^
    ((edgeColor c (a 1) v == l) ^^ ((edgeColor c (a 2) v == l) ^^ false))) = (l == k)) ↔ _
  exact triple_parity_iff_repeat _ _ _
#print axioms singleton_signature_iff_repeat



def neighbors {n : Nat} (v : Fin n) : List (Fin n) := (List.finRange n).erase v

def degree {n r : Nat} (c : Fin n → Fin n → Fin r) (v : Fin n) (k : Fin r) : Nat :=
  ((neighbors v).filter fun u => edgeColor c u v == k).length

def degreeList {n r : Nat} (c : Fin n → Fin n → Fin r) (v : Fin n) : List Nat :=
  (List.finRange r).map (degree c v)

theorem neighbors_length {n : Nat} (v : Fin n) : (neighbors v).length = n - 1 := by
  have hv : v ∈ List.finRange n := by simp [List.finRange, List.mem_ofFn]
  simpa [neighbors] using List.length_erase_of_mem hv

private theorem nodup_count_one' {α : Type} [DecidableEq α] (l : List α) (h : l.Nodup)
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

theorem degreeList_sum {n r : Nat} (c : Fin n → Fin n → Fin r) (v : Fin n) :
    (degreeList c v).sum = n-1 := by
  have hd := double_count (List.finRange r) (neighbors v) (fun k u => edgeColor c u v == k)
  change (degreeList c v).sum = _ at hd
  have hcount : ∀ u ∈ neighbors v,
      ((List.finRange r).filter fun k => edgeColor c u v == k).length = 1 := by
    intro u hu
    have hm : edgeColor c u v ∈ List.finRange r := by simp [List.finRange, List.mem_ofFn]
    have hn : (List.finRange r).Nodup := by
      exact (finRange_increasing r).imp (by intro a b h he; subst b; omega)
    have hc := nodup_count_one' (List.finRange r) hn (edgeColor c u v) hm
    have hs : (fun k : Fin r => edgeColor c u v == k) =
        (fun k : Fin r => k == edgeColor c u v) := by
      funext k
      by_cases hk : edgeColor c u v = k
      · subst k; rfl
      · exact (beq_eq_false_iff_ne.mpr hk).trans (beq_eq_false_iff_ne.mpr (Ne.symm hk)).symm
    rw [hs]
    simpa [List.count, List.countP_eq_length_filter] using hc
  have he : ((neighbors v).map fun u =>
      ((List.finRange r).filter fun k => edgeColor c u v == k).length).sum =
      (neighbors v).length := by
    have heq : ((neighbors v).map fun u =>
        ((List.finRange r).filter fun k => edgeColor c u v == k).length) =
        (neighbors v).map (fun _ => 1) := by
      apply List.map_congr_left
      intro u hu
      exact hcount u hu
    rw [heq, sum_const]
    simp
  rw [he, neighbors_length] at hd
  exact hd
theorem degreeList_balanced_minimum {n r : Nat} (c : Fin n → Fin n → Fin r) (v : Fin n) :
    balancedValue n r ≤ ((degreeList c v).map (g (n-1))).sum := by
  have h := balanced_minimum n (degreeList c v) (degreeList_sum c v)
  simpa [degreeList] using h
#print axioms degreeList_sum
#print axioms degreeList_balanced_minimum



def repeatedColor {r : Nat} (x y z k : Fin r) : Prop :=
  (x = k ∧ y = k) ∨ (x = k ∧ z = k) ∨ (y = k ∧ z = k)

theorem repeatedColor_unique {r : Nat} (x y z k l : Fin r)
    (hk : repeatedColor x y z k) (hl : repeatedColor x y z l) : k = l := by
  simp only [repeatedColor] at hk hl
  rcases hk with ⟨hx, hy⟩ | ⟨hx, hz⟩ | ⟨hy, hz⟩ <;>
    rcases hl with ⟨hx', hy'⟩ | ⟨hx', hz'⟩ | ⟨hy', hz'⟩ <;> simp_all

theorem repeatedColor_exists_iff {r : Nat} (x y z : Fin r) :
    (∃ k, repeatedColor x y z k) ↔ x = y ∨ x = z ∨ y = z := by
  constructor
  · intro ⟨k, hk⟩
    rcases hk with ⟨hx, hy⟩ | ⟨hx, hz⟩ | ⟨hy, hz⟩
    · exact Or.inl (hx.trans hy.symm)
    · exact Or.inr (Or.inl (hx.trans hz.symm))
    · exact Or.inr (Or.inr (hy.trans hz.symm))
  · intro h
    rcases h with h | h | h
    · exact ⟨x, Or.inl ⟨rfl, h.symm⟩⟩
    · exact ⟨x, Or.inr (Or.inl ⟨rfl, h.symm⟩)⟩
    · exact ⟨y, Or.inr (Or.inr ⟨rfl, h.symm⟩)⟩

theorem singleton_signature_iff_repeatedColor {n r : Nat} (c : Fin n → Fin n → Fin r)
    (a : Fin 3 → Fin n) (v : Fin n) :
    (∃ k, singleSignature c a v k) ↔ ∃ k,
      repeatedColor (edgeColor c (a 0) v) (edgeColor c (a 1) v) (edgeColor c (a 2) v) k := by
  rw [singleton_signature_iff_repeat, repeatedColor_exists_iff]

theorem finite_bound_of_exact_local_count {n r : Nat} (c : Fin n → Fin n → Fin r)
    (h : Valid c)
    (hcount : ∀ v : Fin n, ((tripleList n).filter (incidence c v)).length =
      ((degreeList c v).map (g (n-1))).sum) :
    n * balancedValue n r ≤ (r+2) * choose n 3 := by
  apply finite_bound_of_local c h
  intro v
  rw [hcount v]
  exact degreeList_balanced_minimum c v
#print axioms singleton_signature_iff_repeatedColor
#print axioms finite_bound_of_exact_local_count



private theorem filter_false_list {α : Type} (xs : List α) :
    xs.filter (fun _ => false) = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem selections_all_filter {α : Type} (xs : List α) (p : α → Bool) (k : Nat) :
    ((selections k xs).filter fun s => s.all p) = selections k (xs.filter p) := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases k with
    | zero => simp [selections]
    | succ k =>
      cases hp : p x with
      | false =>
        simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, selections,
          List.filter_append, List.filter_map, List.all_cons, Bool.false_and, Function.comp_def, List.map_nil, List.nil_append]
        rw [filter_false_list]
        simpa using ih (k+1)
      | true =>
        simp only [List.filter_cons, hp, ↓reduceIte, selections,
          List.filter_append, List.filter_map, Function.comp_def, List.all_cons, Bool.true_and]
        rw [ih k, ih (k+1)]

theorem select_all_count {α : Type} (xs : List α) (p : α → Bool) (k : Nat) :
    ((selections k xs).filter fun s => s.all p).length = choose (xs.filter p).length k := by
  rw [selections_all_filter, selections_length]
#print axioms select_all_count



def pairAndOther {α : Type} (xs : List α) (p : α → Bool) : List (List α × α) :=
  (selections 2 (xs.filter p)).flatMap fun pair =>
    (xs.filter fun x => !(p x)).map fun other => (pair, other)

theorem pairAndOther_length {α : Type} (xs : List α) (p : α → Bool) :
    (pairAndOther xs p).length = choose (xs.filter p).length 2 *
      (xs.length - (xs.filter p).length) := by
  have hsplit : (xs.filter p).length + (xs.filter fun x => !(p x)).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases hp : p x <;> simp [List.filter_cons, hp, ih] <;> omega
  have hh : ∀ pairs : List (List α),
      (pairs.flatMap fun pair => (xs.filter fun x => !(p x)).map fun other => (pair, other)).length =
        pairs.length * (xs.filter fun x => !(p x)).length := by
    intro pairs
    induction pairs with
    | nil => simp
    | cons pair pairs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih, Nat.succ_mul]
      omega
  rw [pairAndOther, hh, selections_length]
  have he : (xs.filter fun x => !(p x)).length = xs.length - (xs.filter p).length := by omega
  rw [he]
#print axioms pairAndOther_length



def exactSelections {α : Type} (xs : List α) (p : α → Bool) (k j : Nat) : List (List α) :=
  (selections k xs).filter fun ys => (ys.filter p).length == j

theorem exactSelections_zero_of_lt {α : Type} (xs : List α) (p : α → Bool) (k j : Nat) (hkj : k < j) :
    (exactSelections xs p k j).length = 0 := by
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro ys hm
  have hf := List.mem_filter.mp hm
  have hs := (selections_mem_iff xs ys k).mp hf.1
  have he : (ys.filter p).length = j := beq_iff_eq.mp hf.2
  have hle := List.length_filter_le p ys
  omega

theorem exactSelections_count {α : Type} (xs : List α) (p : α → Bool) (k j : Nat) (hjk : j ≤ k) :
    (exactSelections xs p k j).length =
      choose (xs.filter p).length j * choose (xs.filter fun x => !(p x)).length (k-j) := by
  induction xs generalizing k j with
  | nil =>
    cases k <;> cases j <;> simp [exactSelections, selections, choose] at *
  | cons x xs ih =>
    cases k with
    | zero =>
      have : j = 0 := by omega
      subst j
      cases hp : p x <;> simp [exactSelections, selections, choose, hp]
    | succ k =>
      cases j with
      | zero =>
        cases hp : p x with
        | false =>
          simp only [exactSelections, selections, List.filter_append, List.filter_map, Function.comp_def,
            List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.length_append,
            List.length_map, List.length_cons, Nat.sub_zero, choose] at *
          have h1 := ih k 0 (by omega)
          have h2 := ih (k+1) 0 (by omega)
          simp only [exactSelections, choose, Nat.one_mul, Nat.sub_zero] at h1 h2
          omega
        | true =>
          simp only [exactSelections, selections, List.filter_append, List.filter_map, Function.comp_def,
            List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.length_append,
            List.length_map, List.length_cons, Nat.sub_zero, choose, Nat.succ_ne_zero, beq_iff_eq,
            Bool.false_eq_true, Nat.one_mul] at *
          have hzero : (List.filter (fun ys => (ys.filter p).length + 1 == 0) (selections k xs)).length = 0 := by
            have hf : (fun ys : List α => (ys.filter p).length + 1 == 0) = (fun _ => false) := by
              funext ys
              simp
            rw [hf]
            induction selections k xs with
            | nil => rfl
            | cons x xs ih => simp [ih]
          rw [hzero, Nat.zero_add]
          simpa [exactSelections, choose] using ih (k+1) 0 (by omega)
      | succ j =>
        cases hp : p x with
        | true =>
          simp only [exactSelections, selections, List.filter_append, List.filter_map, Function.comp_def,
            List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.length_append,
            List.length_map, List.length_cons, Nat.succ_sub_succ_eq_sub, Nat.succ.injEq,
            Nat.add_mul, choose] at *
          have heq : (fun ys : List α => (ys.filter p).length + 1 == j+1) =
              (fun ys : List α => (ys.filter p).length == j) := by
            funext ys
            simp
          rw [heq]
          have h1 := ih k j (by omega)
          have h2 := ih (k+1) (j+1) (by omega)
          simp only [exactSelections, Nat.succ_sub_succ_eq_sub] at h1 h2
          omega
        | false =>
          simp only [exactSelections, selections, List.filter_append, List.filter_map, Function.comp_def,
            List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.length_append,
            List.length_map, List.length_cons, Nat.succ_sub_succ_eq_sub] at *
          by_cases hjk' : j+1 ≤ k
          · have h1 := ih k (j+1) hjk'
            have h2 := ih (k+1) (j+1) (by omega)
            simp only [exactSelections, Nat.succ_sub_succ_eq_sub] at h1 h2
            have hd : k - (j+1) + 1 = k-j := by omega
            have hr : choose ((List.filter (fun x => !p x) xs).length+1) (k-j) =
                choose (List.filter (fun x => !p x) xs).length (k-(j+1)) +
                choose (List.filter (fun x => !p x) xs).length (k-j) := by
              have hc : choose ((List.filter (fun x => !p x) xs).length+1) ((k-(j+1))+1) =
                  choose (List.filter (fun x => !p x) xs).length (k-(j+1)) +
                  choose (List.filter (fun x => !p x) xs).length ((k-(j+1))+1) := rfl
              simpa [hd] using hc
            rw [hr, Nat.mul_add]
            omega
          · have jeq : j = k := by omega
            subst j
            have hz := exactSelections_zero_of_lt xs p k (k+1) (by omega)
            have h2 := ih (k+1) (k+1) (by omega)
            simp only [exactSelections, Nat.sub_self, choose, Nat.mul_one] at hz h2 ⊢
            omega
#print axioms exactSelections_count



theorem aab_count {α : Type} (xs : List α) (p : α → Bool) :
    (exactSelections xs p 3 2).length = choose (xs.filter p).length 2 *
      (xs.length - (xs.filter p).length) := by
  have h := exactSelections_count xs p 3 2 (by omega)
  have hsplit : (xs.filter p).length + (xs.filter fun x => !(p x)).length = xs.length := by
    clear h
    induction xs with
    | nil => rfl
    | cons x xs ih => cases hp : p x <;> simp [List.filter_cons, hp, ih] <;> omega
  have he : (xs.filter fun x => !(p x)).length = xs.length - (xs.filter p).length := by omega
  simpa [choose_one, he] using h
#print axioms aab_count



def repeatedSelections {α : Type} (xs : List α) (p : α → Bool) : List (List α) :=
  (selections 3 xs).filter fun ys =>
    ((ys.filter p).length == 2) || ((ys.filter p).length == 3)

theorem repeatedSelections_count {α : Type} (xs : List α) (p : α → Bool) :
    (repeatedSelections xs p).length = g xs.length (xs.filter p).length := by
  have h2 := aab_count xs p
  have h3 := exactSelections_count xs p 3 3 (by omega)
  simp only [Nat.sub_self, choose, Nat.mul_one] at h3
  have hsplit : ∀ ys : List (List α),
    (ys.filter (fun zs => ((zs.filter p).length == 2) || ((zs.filter p).length == 3))).length =
    (ys.filter (fun zs => ((zs.filter p).length == 2))).length +
    (ys.filter (fun zs => ((zs.filter p).length == 3))).length := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      have hm : (y.filter p).length ≠ 2 ∨ (y.filter p).length ≠ 3 := by omega
      cases h2 : (y.filter p).length == 2 <;> cases h3 : (y.filter p).length == 3 <;>
        simp only [List.filter_cons, h2, h3, Bool.false_or, Bool.true_or, Bool.false_eq_true,
          ↓reduceIte, List.length_cons] <;> simp_all <;> omega
  rw [repeatedSelections, hsplit]
  change (exactSelections xs p 3 2).length + (exactSelections xs p 3 3).length = _
  rw [h2, h3]
  rfl
#print axioms repeatedSelections_count



theorem neighbor_selections {n : Nat} (v : Fin n) (k : Nat) :
    selections k (neighbors v) =
      (selections k (List.finRange n)).filter (fun ys => ys.all (fun u => u != v)) := by
  have hn : (List.finRange n).Nodup :=
    (finRange_increasing n).imp (by intro a b h he; subst b; omega)
  rw [neighbors, List.Nodup.erase_eq_filter hn, ← selections_all_filter]
theorem repeated_neighbor_selections_count {n r : Nat} (c : Fin n → Fin n → Fin r)
    (v : Fin n) (k : Fin r) :
    (repeatedSelections (neighbors v) (fun u => edgeColor c u v == k)).length =
      g (n-1) (degree c v k) := by
  simpa [neighbors_length, degree] using repeatedSelections_count (neighbors v) (fun u => edgeColor c u v == k)
#print axioms neighbor_selections
#print axioms repeated_neighbor_selections_count



theorem disjoint_color_counts {α : Type} {r : Nat} (xs : List α) (f : α → Fin r)
    (k l : Fin r) (hkl : k ≠ l) :
    (xs.filter (fun x => f x == k)).length + (xs.filter (fun x => f x == l)).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hk : (f x == k) <;> cases hl : (f x == l) <;>
      simp only [List.filter_cons, hk, hl, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> try omega
    have ek : f x = k := beq_iff_eq.mp hk
    have el : f x = l := beq_iff_eq.mp hl
    exact False.elim (hkl (ek.symm.trans el))

theorem repeated_selected_color_unique {α : Type} {r : Nat} (xs : List α) (f : α → Fin r)
    (hl : xs.length = 3) (k l : Fin r)
    (hk : 2 ≤ (xs.filter fun x => f x == k).length)
    (hl' : 2 ≤ (xs.filter fun x => f x == l).length) : k = l := by
  apply Classical.byContradiction
  intro hne
  have h := disjoint_color_counts xs f k l hne
  omega
#print axioms repeated_selected_color_unique

private theorem finRange_nodup (r : Nat) : (List.finRange r).Nodup :=
  (finRange_increasing r).imp (by intro a b h eq; subst b; omega)

noncomputable def existsColor {r : Nat} (p : Fin r → Bool) : Bool := by
  classical
  exact decide (∃ k, p k = true)

theorem unique_filter_count {r : Nat} (p : Fin r → Bool)
    (hu : ∀ k l, p k = true → p l = true → k = l) :
    ((List.finRange r).filter p).length = (if existsColor p then 1 else 0) := by
  classical
  by_cases h : ∃ k, p k = true
  · obtain ⟨k, hk⟩ := h
    have hm : k ∈ (List.finRange r).filter p := by
      simp [List.mem_filter, List.finRange, List.mem_ofFn, hk]
    have hpos := List.length_pos_of_mem hm
    have hnod : ((List.finRange r).filter p).Nodup := (finRange_nodup r).filter p
    have hsub : ∀ l ∈ (List.finRange r).filter p, l ∈ [k] := by
      intro l hl
      have hp := (List.mem_filter.mp hl).2
      have he := hu l k hp hk
      simp [he]
    have hle := nodup_subset_length ((List.finRange r).filter p) [k] hnod hsub
    simp only [List.length_cons, List.length_nil] at hle
    simp only [existsColor, show (∃ k, p k = true) from ⟨k, hk⟩, decide_true, ↓reduceIte]
    omega
  · have hempty : (List.finRange r).filter p = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro k hk
      exact h ⟨k, (List.mem_filter.mp hk).2⟩
    simp [hempty, existsColor, h]

-- Double-counting partitions the list by its unique matching color.
theorem sum_unique_color_filters {α : Type} {r : Nat} (xs : List α) (p : α → Fin r → Bool)
    (hu : ∀ x ∈ xs, ∀ k l, p x k = true → p x l = true → k = l) :
    ((List.finRange r).map (fun k => (xs.filter (fun x => p x k)).length)).sum =
      (xs.filter (fun x => existsColor (p x))).length := by
  classical
  have hh := double_count (List.finRange r) xs (fun k x => p x k)
  rw [hh, filter_length_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  have hc := unique_filter_count (p x) (hu x hx)
  exact hc
#print axioms sum_unique_color_filters



def repeatedBool {α : Type} {r : Nat} (f : α → Fin r) (ys : List α) (k : Fin r) : Bool :=
  decide (2 ≤ (ys.filter (fun x => f x == k)).length)

theorem repeated_filter_eq {α : Type} {r : Nat} (xs : List α) (f : α → Fin r) (k : Fin r) :
    ((selections 3 xs).filter (fun ys => repeatedBool f ys k)) =
      repeatedSelections xs (fun x => f x == k) := by
  unfold repeatedSelections
  apply List.filter_congr
  intro ys hy
  have hlen := ((selections_mem_iff xs ys 3).mp hy).2
  have hle := List.length_filter_le (fun x => f x == k) ys
  unfold repeatedBool
  have hh : (ys.filter (fun x => f x == k)).length ≤ 3 := by omega
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
  omega

theorem raw_local_count {n r : Nat} (c : Fin n → Fin n → Fin r) (v : Fin n) :
    ((selections 3 (neighbors v)).filter
      (fun ys => existsColor (repeatedBool (fun u => edgeColor c u v) ys))).length =
      ((degreeList c v).map (g (n-1))).sum := by
  let f := fun u => edgeColor c u v
  have hu : ∀ ys ∈ selections 3 (neighbors v), ∀ k l,
      repeatedBool f ys k = true → repeatedBool f ys l = true → k = l := by
    intro ys hys k l hk hl
    have hlen := ((selections_mem_iff (neighbors v) ys 3).mp hys).2
    apply repeated_selected_color_unique ys f hlen k l
    · exact of_decide_eq_true hk
    · exact of_decide_eq_true hl
  have hp := sum_unique_color_filters (selections 3 (neighbors v)) (repeatedBool f) hu
  have hmap : ((List.finRange r).map (fun k =>
      ((selections 3 (neighbors v)).filter (fun ys => repeatedBool f ys k)).length)) =
      (degreeList c v).map (g (n-1)) := by
    simp only [degreeList, List.map_map]
    apply List.map_congr_left
    intro k hk
    rw [repeated_filter_eq]
    exact repeated_neighbor_selections_count c v k
  rw [hmap] at hp
  exact hp.symm
#print axioms raw_local_count



theorem triple_as_list {n : Nat} (s : Triples n) :
    ∃ x y z, s.val = [x,y,z] := by
  have h := (increasingTriples_spec s.property).1
  cases hv : s.val with
  | nil => simp [hv] at h
  | cons x xs =>
    cases xs with
    | nil => simp [hv] at h
    | cons y ys =>
      cases ys with
      | nil => simp [hv] at h
      | cons z zs =>
        cases zs with
        | nil => exact ⟨x,y,z,rfl⟩
        | cons w ws => simp [hv] at h

theorem count_three_repeat {α : Type} {r : Nat} (f : α → Fin r) (x y z : α) (k : Fin r) :
    2 ≤ ([x,y,z].filter (fun u => f u == k)).length ↔ repeatedColor (f x) (f y) (f z) k := by
  cases hx : (f x == k) <;> cases hy : (f y == k) <;> cases hz : (f z == k) <;>
    simp_all [List.filter_cons, repeatedColor, beq_iff_eq] <;> omega

theorem incidence_raw {n r : Nat} (c : Fin n → Fin n → Fin r) (v : Fin n) (s : Triples n) :
    incidence c v s = ((s.val.all (fun u => u != v)) &&
      existsColor (repeatedBool (fun u => edgeColor c u v) s.val)) := by
  classical
  obtain ⟨x,y,z,he⟩ := triple_as_list s
  apply Bool.eq_iff_iff.mpr
  simp only [incidence, decide_eq_true_eq, Bool.and_eq_true, existsColor]
  have hv : (∀ i, tripleVertex s i ≠ v) ↔ s.val.all (fun u => u != v) = true := by
    rw [he]
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne]
    constructor
    · intro h
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      simpa [tripleVertex, he] using And.intro h0 (And.intro h1 h2)
    · rintro ⟨h0,h1,h2⟩ i
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
        have := i.isLt
        have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
        rcases this with h | h | h <;> simp [Fin.ext_iff, h] <;> omega
      rcases hi with rfl | rfl | rfl <;> simp_all [tripleVertex, he]
  rw [← hv]
  congr 1
  rw [singleton_signature_iff_repeatedColor]
  simp only [repeatedBool, decide_eq_true_eq]
  have hslen : s.val.length = 3 := (increasingTriples_spec s.property).1
  have h0 : tripleVertex s 0 = x := by
    change s.val[0]'(by omega) = x
    simp [he]
  have h1 : tripleVertex s 1 = y := by
    change s.val[1]'(by omega) = y
    simp [he]
  have h2 : tripleVertex s 2 = z := by
    change s.val[2]'(by omega) = z
    simp [he]
  simp only [h0, h1, h2, he, count_three_repeat]
theorem incidence_count_eq_raw {n r : Nat} (c : Fin n → Fin n → Fin r) (v : Fin n) :
    ((tripleList n).filter (incidence c v)).length =
    ((selections 3 (neighbors v)).filter
      (fun ys => existsColor (repeatedBool (fun u => edgeColor c u v) ys))).length := by
  let q : List (Fin n) → Bool := fun ys => ys.all (fun u => u != v)
  let t : List (Fin n) → Bool := fun ys => existsColor (repeatedBool (fun u => edgeColor c u v) ys)
  have hf : ((tripleList n).filter (incidence c v)) =
      ((tripleList n).filter (fun s => q s.val && t s.val)) := by
    apply List.filter_congr
    intro s hs
    exact incidence_raw c v s
  have hm : (((tripleList n).filter (incidence c v)).map Subtype.val) =
      (increasingTriples n).filter (fun ys => q ys && t ys) := by
    rw [hf]
    change (((increasingTriples n).attach.filter ((fun ys => q ys && t ys) ∘ Subtype.val)).map Subtype.val) = _
    rw [← List.filter_map, List.attach_map_subtype_val]
  have hl := congrArg List.length hm
  simp only [List.length_map] at hl
  rw [hl, neighbor_selections]
  change ((selections 3 (List.finRange n)).filter (fun ys => q ys && t ys)).length =
    (((selections 3 (List.finRange n)).filter q).filter t).length
  rw [List.filter_filter]
  congr 2
  funext ys
  exact Bool.and_comm _ _

theorem exact_local_count {n r : Nat} (c : Fin n → Fin n → Fin r) (v : Fin n) :
    ((tripleList n).filter (incidence c v)).length =
      ((degreeList c v).map (g (n-1))).sum := by
  rw [incidence_count_eq_raw]
  exact raw_local_count c v

theorem finite_lower_bound (n r : Nat) (c : Fin n → Fin n → Fin r) (h : Valid c) :
    n * balancedValue n r ≤ (r+2) * choose n 3 := by
  exact finite_bound_of_exact_local_count c h (exact_local_count c)
#print axioms incidence_raw
#print axioms exact_local_count
#print axioms finite_lower_bound

end OddRamsey.Sqrt3
