import Std

/-!
# Accounting rules: one object, several ways to read it

Shared vocabulary for the framework in `framework.md`.

A *checker* `C x y` takes a visible input `x` and a hidden witness `y` drawn from a
finite list `ys`.  Complexity models differ only in how the number of accepted
witnesses becomes an answer: exactly (at most one witness), by existence, or modulo
a number.  The first lemmas say how the readings relate and how checkers combine.

The second half states the transfer principle used to test lower-bound ideas: an
argument that is sound for a model can never prove more than that model's cost.
-/

namespace Accounting

variable {α β γ F : Type}

/-! ## Readings of a checker -/

/-- Number of accepted witnesses of `x`. -/
def count (C : α → β → Bool) (ys : List β) (x : α) : Nat :=
  (ys.filter (C x)).length

/-- Exact reading: the count itself is the answer.  Ordinary circuits and
unambiguous checkers read this way. -/
def Exact (C : α → β → Bool) (ys : List β) (f : α → Bool) : Prop :=
  ∀ x, count C ys x = if f x then 1 else 0

/-- Existential reading: accept when some witness is accepted. -/
def Exists (C : α → β → Bool) (ys : List β) (f : α → Bool) : Prop :=
  ∀ x, f x = true ↔ 0 < count C ys x

/-- Modular reading: the count agrees with the answer modulo `p`. -/
def Mod (p : Nat) (C : α → β → Bool) (ys : List β) (f : α → Bool) : Prop :=
  ∀ x, count C ys x % p = (if f x then 1 else 0) % p

/-- An exact checker is correct modulo every number. -/
theorem exact_mod (p : Nat) {C : α → β → Bool} {ys : List β} {f : α → Bool}
    (h : Exact C ys f) : Mod p C ys f := by
  intro x
  rw [h x]

/-- An exact checker is correct under the existential reading. -/
theorem exact_exists {C : α → β → Bool} {ys : List β} {f : α → Bool}
    (h : Exact C ys f) : Exists C ys f := by
  intro x
  rw [h x]
  cases f x <;> simp

/-! ## Combining checkers -/

/-- All pairs of witnesses. -/
def pairs (ys : List β) (zs : List γ) : List (β × γ) :=
  ys.flatMap fun y => zs.map fun z => (y, z)

/-- Run two checkers on separate witnesses and accept when both accept. -/
def both (C : α → β → Bool) (D : α → γ → Bool) : α → β × γ → Bool :=
  fun x w => C x w.1 && D x w.2

/-- Pairing every witness in `zs` with one fixed `y`. -/
theorem length_filter_fixed (C : α → β → Bool) (D : α → γ → Bool) (zs : List γ) (x : α) (y : β) :
    ((zs.map fun z => (y, z)).filter (both C D x)).length =
      if C x y then (zs.filter (D x)).length else 0 := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    cases hy : C x y <;> cases hz : D x z <;> simp [both, hy, hz] at ih ⊢ <;> exact ih

/-- A product of sums is one sum over joint witnesses. -/
theorem count_both (C : α → β → Bool) (D : α → γ → Bool) (ys : List β) (zs : List γ) (x : α) :
    count (both C D) (pairs ys zs) x = count C ys x * count D zs x := by
  induction ys with
  | nil => simp [count, pairs]
  | cons y ys ih =>
    have ih' : ((pairs ys zs).filter (both C D x)).length =
        (ys.filter (C x)).length * (zs.filter (D x)).length := ih
    have hfix := length_filter_fixed C D zs x y
    have hsplit : ((pairs (y :: ys) zs).filter (both C D x)).length =
        ((zs.map fun z => (y, z)).filter (both C D x)).length +
          ((pairs ys zs).filter (both C D x)).length := by
      simp [pairs, List.filter_append]
    show ((pairs (y :: ys) zs).filter (both C D x)).length =
      ((y :: ys).filter (C x)).length * (zs.filter (D x)).length
    rw [hsplit, hfix, ih']
    cases hy : C x y
    · simp [hy]
    · simp [hy, Nat.succ_mul, Nat.add_comm]

/-- Add one witness that is always accepted. -/
def withDefault (C : α → β → Bool) : α → Option β → Bool :=
  fun x w => match w with
    | none => true
    | some y => C x y

theorem length_filter_some (C : α → β → Bool) (ys : List β) (x : α) :
    ((ys.map some).filter (withDefault C x)).length = (ys.filter (C x)).length := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    cases hy : C x y <;> simp [withDefault, hy] at ih ⊢ <;> exact ih

/-- The default witness adds one to the count. -/
theorem count_withDefault (C : α → β → Bool) (ys : List β) (x : α) :
    count (withDefault C) (none :: ys.map some) x = count C ys x + 1 := by
  have h := length_filter_some C ys x
  show ((none :: ys.map some).filter (withDefault C x)).length = (ys.filter (C x)).length + 1
  rw [List.filter_cons_of_pos (by rfl), List.length_cons, h]

/-! ## The parity identity behind the counting ceiling

For one input, let `A` list the numbers of witnesses that survive each hash.
`1 + ∏ (1 + a)` is even when every `a` is even, and odd when some `a` is odd. -/

/-- `∏ (1 + a)` over a list. -/
def prodSucc : List Nat → Nat
  | [] => 1
  | a :: as => (1 + a) * prodSucc as

theorem prodSucc_all_even (A : List Nat) (h : ∀ a ∈ A, a % 2 = 0) : prodSucc A % 2 = 1 := by
  induction A with
  | nil => rfl
  | cons a as ih =>
    have ha : a % 2 = 0 := h a (by simp)
    have hs : prodSucc as % 2 = 1 := ih fun b hb => h b (by simp [hb])
    have h1 : (1 + a) % 2 = 1 := by omega
    simp [prodSucc, Nat.mul_mod, h1, hs]

theorem prodSucc_some_odd (A : List Nat) (h : ∃ a ∈ A, a % 2 = 1) : prodSucc A % 2 = 0 := by
  induction A with
  | nil => simp at h
  | cons a as ih =>
    obtain ⟨b, hb, hodd⟩ := h
    rcases List.mem_cons.mp hb with rfl | hmem
    · have h1 : (1 + b) % 2 = 0 := by omega
      simp [prodSucc, Nat.mul_mod, h1]
    · have hs : prodSucc as % 2 = 0 := ih ⟨b, hmem, hodd⟩
      simp [prodSucc, Nat.mul_mod, hs]

/-- No witness anywhere: the joined count is even. -/
theorem ceiling_reject (A : List Nat) (h : ∀ a ∈ A, a % 2 = 0) : (1 + prodSucc A) % 2 = 0 := by
  have := prodSucc_all_even A h
  omega

/-- Some hash leaves an odd number of witnesses: the joined count is odd. -/
theorem ceiling_accept (A : List Nat) (h : ∃ a ∈ A, a % 2 = 1) : (1 + prodSucc A) % 2 = 1 := by
  have := prodSucc_some_odd A h
  omega

/-! ## Models, sound arguments and the transfer principle -/

/-- A model says which sizes suffice for which functions. -/
structure Model (F : Type) where
  realizes : F → Nat → Prop

/-- A lower-bound argument is sound for a model when it never exceeds a size
the model achieves. -/
def Sound (L : F → Nat) (M : Model F) : Prop :=
  ∀ f s, M.realizes f s → L f ≤ s

/-- Every network of the first model is a network of the second. -/
def Includes (M₁ M₂ : Model F) : Prop :=
  ∀ f s, M₁.realizes f s → M₂.realizes f s

/-- Soundness for a larger model gives soundness for a smaller one. -/
theorem sound_of_includes {L : F → Nat} {M₁ M₂ : Model F}
    (hinc : Includes M₁ M₂) (h : Sound L M₂) : Sound L M₁ :=
  fun f s hs => h f s (hinc f s hs)

/-- Transfer principle: a sound argument cannot exceed any size the model achieves. -/
theorem transfer {L : F → Nat} {M : Model F} (h : Sound L M) {f : F} {u : Nat}
    (hu : M.realizes f u) : L f ≤ u :=
  h f u hu

/-- A barrier, stated once: if the argument is also sound for a model in which the
target costs at most `u`, it cannot prove a bound above `u` for any model. -/
theorem no_bound_above {L : F → Nat} {M : Model F} (h : Sound L M) {f : F} {u : Nat}
    (hu : M.realizes f u) : ¬ u < L f :=
  Nat.not_lt.mpr (transfer h hu)

#print axioms exact_mod
#print axioms exact_exists
#print axioms count_both
#print axioms count_withDefault
#print axioms ceiling_reject
#print axioms ceiling_accept
#print axioms sound_of_includes
#print axioms no_bound_above

/-! ## Alternating sums of collision-parity tests

Each candidate can be omitted with weight +1 or included with weight -1.
Including a candidate of odd multiplicity flips the even-collision answer.
The argument is over the integers so it can be reduced in any characteristic. -/

def selectorSum : List Nat → Bool → Int
  | [], even => if even then 1 else 0
  | k :: ks, even =>
    selectorSum ks even - selectorSum ks (if k % 2 = 1 then !even else even)

theorem selector_cancel {ks : List Nat} (h : ∃ k ∈ ks, k % 2 = 0) (even : Bool) :
    selectorSum ks even = 0 := by
  induction ks generalizing even with
  | nil => simp at h
  | cons k ks ih =>
    by_cases hk : k % 2 = 1
    · obtain ⟨j, hj, he⟩ := h
      rcases List.mem_cons.mp hj with rfl | hj
      · omega
      · simp [selectorSum, hk, ih ⟨j, hj, he⟩]
    · simp [selectorSum, hk]

theorem selector_ones (ks : List Nat) (h : ∀ k ∈ ks, k = 1) :
    selectorSum (1 :: ks) true = (2 : Int) ^ ks.length ∧
    selectorSum (1 :: ks) false = -((2 : Int) ^ ks.length) := by
  induction ks with
  | nil => decide
  | cons k ks ih =>
    have hk := h k (List.mem_cons_self ..)
    subst k
    obtain ⟨ht, hf⟩ := ih (fun a ha => h a (List.mem_cons_of_mem 1 ha))
    change selectorSum (1 :: ks) true - selectorSum (1 :: ks) false = _ ∧
      selectorSum (1 :: ks) false - selectorSum (1 :: ks) true = _
    rw [ht, hf]
    simp only [List.length_cons, Int.pow_succ]
    omega

private theorem length_le_sum_pos (ks : List Nat) (h : ∀ k ∈ ks, 0 < k) :
    ks.length ≤ ks.sum := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have htail := ih (fun a ha => h a (List.mem_cons_of_mem k ha))
    have hk := h k (List.mem_cons_self ..)
    simp only [List.length_cons, List.sum_cons]
    omega

theorem ones_of_odd_budget {ks : List Nat} (budget : ks.sum ≤ ks.length)
    (odd : ∀ k ∈ ks, k % 2 = 1) : ∀ k ∈ ks, k = 1 := by
  induction ks with
  | nil => simp
  | cons a ks ih =>
    have ha := odd a (List.mem_cons_self ..)
    have ho : ∀ k ∈ ks, k % 2 = 1 := fun k hk => odd k (List.mem_cons_of_mem a hk)
    have lower := length_le_sum_pos ks (fun k hk => by have := ho k hk; omega)
    simp only [List.sum_cons, List.length_cons] at budget
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · omega
    · exact ih (by omega) ho k hk

/-- With at most one input word per candidate on average, the signed contraction
rejects every multiplicity profile except all ones. The base even bit is true
on that profile, because then the original words were distinct. -/
theorem selector_distinct (a : Nat) (ks : List Nat) (even : Bool)
    (budget : (a :: ks).sum ≤ (a :: ks).length)
    (base : (∀ k ∈ a :: ks, k = 1) → even = true) :
    selectorSum (a :: ks) even =
      if ∀ k ∈ a :: ks, k = 1 then (2 : Int) ^ ks.length else 0 := by
  by_cases h : ∀ k ∈ a :: ks, k = 1
  · rw [ite_eq_left h, base h]
    have ha := h a (List.mem_cons_self ..)
    subst a
    exact (selector_ones ks (fun k hk => h k (List.mem_cons_of_mem 1 hk))).1
  · rw [ite_eq_right h]
    apply selector_cancel
    apply Classical.byContradiction
    intro hn
    apply h
    apply ones_of_odd_budget budget
    intro k hk
    have nz : k % 2 ≠ 0 := fun hz => hn ⟨k, hk, hz⟩
    omega

#print axioms selector_distinct

private theorem tally_cons (ys xs : List Nat) (v : Nat) :
    (ys.map (fun y => (v :: xs).count y)).sum =
      (ys.map (fun y => xs.count y)).sum + ys.count v := by
  induction ys with
  | nil => simp
  | cons a ys ih =>
    by_cases h : v = a
    · subst v
      simp only [List.map_cons, List.sum_cons, List.count_cons_self, ih]
      omega
    · simp only [List.map_cons, List.sum_cons, List.count_cons_of_ne h,
        List.count_cons_of_ne (Ne.symm h), ih]
      omega

private theorem tally_budget (ys xs : List Nat) (nd : ys.Nodup) :
    (ys.map (fun y => xs.count y)).sum ≤ xs.length := by
  induction xs with
  | nil =>
    induction ys with
    | nil => decide
    | cons a ys ih => simpa using ih (List.nodup_cons.mp nd).2
  | cons a xs ih =>
    rw [tally_cons, List.length_cons]
    have h := List.nodup_iff_count.mp nd a
    omega

private theorem perm_of_tallies (ys xs : List Nat) (nd : ys.Nodup)
    (len : ys.length = xs.length) (ones : ∀ y ∈ ys, xs.count y = 1) : ys.Perm xs := by
  induction ys generalizing xs with
  | nil => cases xs <;> simp_all
  | cons a ys ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have ha := ones a (List.mem_cons_self ..)
    have mem : a ∈ xs := List.count_pos_iff.mp (by omega)
    apply List.cons_perm_iff_perm_erase.mpr
    refine ⟨mem, ih (xs.erase a) tail ?_ ?_⟩
    · simp only [List.length_erase_of_mem mem]
      simp only [List.length_cons] at len
      omega
    · intro y hy
      have ne : y ≠ a := fun eq => fresh (eq ▸ hy)
      rw [List.count_erase_of_ne ne]
      exact ones y (List.mem_cons_of_mem a hy)

/-- On actual word lists of equal length, a distinct candidate list contributes
exactly the scale factor if it is a permutation of the input list. -/
theorem selector_words (a : Nat) (ys xs : List Nat) (even : Bool)
    (nd : (a :: ys).Nodup) (len : (a :: ys).length = xs.length)
    (base : (a :: ys).Perm xs → even = true) :
    selectorSum ((a :: ys).map (fun y => xs.count y)) even =
      if (a :: ys).Perm xs then (2 : Int) ^ ys.length else 0 := by
  classical
  let ks := ys.map (fun y => xs.count y)
  have iffPerm : (∀ n ∈ xs.count a :: ks, n = 1) ↔ (a :: ys).Perm xs := by
    constructor
    · intro h
      apply perm_of_tallies _ _ nd len
      intro y hy
      exact h _ (List.mem_map.mpr ⟨y, hy, rfl⟩ : xs.count y ∈ (a :: ys).map (fun v => xs.count v))
    · intro hp n hn
      change n ∈ (a :: ys).map (fun y => xs.count y) at hn
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hn
      rw [← hp.count_eq y]
      exact nd.count_of_mem hy
  have budget := tally_budget (a :: ys) xs nd
  rw [← len] at budget
  have hsize : (xs.count a :: ks).sum ≤ (xs.count a :: ks).length := by
    simpa [ks] using budget
  have h := selector_distinct (xs.count a) ks even hsize (fun ones => base (iffPerm.mp ones))
  simpa only [iffPerm, ks, List.length_map, List.map_cons] using h

#print axioms selector_words

/-! ## Collision parity on the actual comparison and reserve words

The two constructors are the disjoint prefixes of the bit encoding.
Reserve words use positions counted from the end of the candidate list. -/

abbrev TaggedWord := Sum Nat Nat

-- Lean 4.34.1 needs this law explicitly for its existing Sum equality.
scoped instance taggedWordLawfulBEq : LawfulBEq TaggedWord where
  rfl := by intro a; cases a <;> exact BEq.rfl (α := Nat)
  eq_of_beq := by
    intro a b h
    cases a <;> cases b
    · exact congrArg Sum.inl (eq_of_beq (α := Nat) h)
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (eq_of_beq (α := Nat) h)

def collisionPairs {α : Type} [BEq α] : List α → Nat
  | [] => 0
  | x :: xs => xs.count x + collisionPairs xs

def realWord (x : Nat) : TaggedWord := .inl x
def reserveWord (j : Nat) : TaggedWord := .inr j

/-- Reordering the pins does not change the number of unordered colliding pairs. -/
theorem collisionPairs_perm {α : Type} [BEq α] [LawfulBEq α] {xs ys : List α}
    (hp : xs.Perm ys) : collisionPairs xs = collisionPairs ys := by
  induction hp with
  | nil => rfl
  | cons a p ih => simp only [collisionPairs, p.count_eq a, ih]
  | swap a b tail =>
    by_cases h : a = b
    · subst b; rfl
    · simp only [collisionPairs, List.count_cons_of_ne h, List.count_cons_of_ne (Ne.symm h)]
      omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def evenPairs (n : Nat) : Bool := decide (n % 2 = 0)

/-- The leaf calls collision parity on the combined list. The two branches
are the two values of a summed selector bit with weights +1 and -1. -/
def signedWordCalls : List Nat → List (Sum Nat Nat) → Int
  | [], zs => if evenPairs (collisionPairs zs) then 1 else 0
  | y :: ys, zs =>
    signedWordCalls ys (reserveWord ys.length :: zs) -
    signedWordCalls ys (realWord y :: zs)

private theorem evenPairs_add (a n : Nat) :
    evenPairs (a + n) = if a % 2 = 1 then !(evenPairs n) else evenPairs n := by
  by_cases ha : a % 2 = 1 <;> by_cases hn : n % 2 = 0 <;> simp [evenPairs, ha, hn] <;> omega

private theorem calls_eq_selector (ys : List Nat) (zs : List TaggedWord)
    (nd : ys.Nodup) (fresh : ∀ j < ys.length, reserveWord j ∉ zs) :
    signedWordCalls ys zs =
    selectorSum (ys.map (fun y => zs.count (realWord y))) (evenPairs (collisionPairs zs)) := by
  induction ys generalizing zs with
  | nil => rfl
  | cons a ys ih =>
    obtain ⟨newWord, ndTail⟩ := List.nodup_cons.mp nd
    have freshTop := fresh ys.length (by simp)
    have freshTail : ∀ j < ys.length, reserveWord j ∉ zs :=
      fun j hj => fresh j (by simp only [List.length_cons]; omega)
    have skipFresh : ∀ j < ys.length, reserveWord j ∉ reserveWord ys.length :: zs := by
      intro j hj
      rintro h
      rcases List.mem_cons.mp h with he | hm
      · exact (Nat.ne_of_lt hj) (Sum.inr.inj he)
      · exact freshTail j hj hm
    have takeFresh : ∀ j < ys.length, reserveWord j ∉ realWord a :: zs := by
      intro j hj
      rintro h
      rcases List.mem_cons.mp h with he | hm
      · cases he
      · exact freshTail j hj hm
    have skipMap :
        ys.map (fun y => (reserveWord ys.length :: zs).count (realWord y)) =
        ys.map (fun y => zs.count (realWord y)) := by
      apply List.map_congr_left
      intro y _
      apply List.count_cons_of_ne
      simp [reserveWord, realWord]
    have takeMap :
        ys.map (fun y => (realWord a :: zs).count (realWord y)) =
        ys.map (fun y => zs.count (realWord y)) := by
      apply List.map_congr_left
      intro y hy
      apply List.count_cons_of_ne
      intro heq
      have : a = y := Sum.inl.inj heq
      exact newWord (this ▸ hy)
    have noReserve : zs.count (reserveWord ys.length) = 0 := List.count_eq_zero.mpr freshTop
    simp only [signedWordCalls, List.map_cons, selectorSum, ih _ ndTail skipFresh,
      ih _ ndTail takeFresh, skipMap, takeMap, collisionPairs, noReserve, Nat.zero_add,
      evenPairs_add]

private theorem count_real (a : Nat) (xs : List Nat) :
    (xs.map realWord).count (realWord a) = xs.count a := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    by_cases h : b = a
    · subst b; simp [ih]
    · have ne : realWord b ≠ realWord a := fun eq => h (Sum.inl.inj eq)
      simp only [List.map_cons, List.count_cons_of_ne ne, List.count_cons_of_ne h, ih]

private theorem zero_collisions_of_nodup {α : Type} [BEq α] [LawfulBEq α] (xs : List α)
    (nd : xs.Nodup) : collisionPairs xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp nd
    simp [collisionPairs, List.count_eq_zero.mpr ha, ih ht]

/-- For a distinct candidate list, sum the actual tagged-list responses.
The source parity is computed from the input itself. -/
theorem tagged_selector_words (a : Nat) (ys xs : List Nat)
    (nd : (a :: ys).Nodup) (len : (a :: ys).length = xs.length) :
    signedWordCalls (a :: ys) (xs.map realWord) =
      if (a :: ys).Perm xs then (2 : Int) ^ ys.length else 0 := by
  have fresh : ∀ j < (a :: ys).length, reserveWord j ∉ xs.map realWord := by
    intro j _ hj
    obtain ⟨v, _, bad⟩ := List.mem_map.mp hj
    cases bad
  rw [calls_eq_selector _ _ nd fresh]
  simp only [count_real]
  apply selector_words a ys xs _ nd len
  intro hp
  have distinct : xs.Nodup := hp.nodup_iff.mp nd
  have tags : (xs.map realWord).Nodup :=
    List.Pairwise.map realWord (fun _ _ ne eq => ne (Sum.inl.inj eq)) distinct
  simp [zero_collisions_of_nodup _ tags, evenPairs]

#print axioms collisionPairs_perm
#print axioms tagged_selector_words

end Accounting
