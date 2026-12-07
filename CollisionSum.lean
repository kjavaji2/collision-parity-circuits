import Accounting

/-! Complete the signed identity at the word-list level by summing over every
candidate tuple. Lists are ordered and repeated candidate words are allowed
in the enumeration. The gate checking strict order makes their contribution zero. -/
namespace CollisionSum
open Accounting

def tuples (b : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | m+1 => (List.range b).flatMap (fun a => (tuples b m).map (a :: ·))

theorem tuple_mem (b m : Nat) (ys : List Nat) :
    ys ∈ tuples b m ↔ ys.length = m ∧ ∀ a ∈ ys, a < b := by
  induction m generalizing ys with
  | zero => cases ys <;> simp [tuples]
  | succ m ih =>
    cases ys with
    | nil => simp [tuples]
    | cons a ys => simp [tuples, ih]; grind

theorem tuple_nodup (b m : Nat) : (tuples b m).Nodup := by
  induction m with
  | zero => simp [tuples]
  | succ m ih =>
    change List.Pairwise (· ≠ ·) (List.flatMap _ _)
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      apply List.pairwise_map.mpr
      exact ih.imp (fun h eq => h (List.cons.inj eq).2)
    · apply (List.nodup_range (n := b)).imp
      intro a c hac xs hx ys hy eq
      obtain ⟨u, _, hu⟩ := List.mem_map.mp hx
      obtain ⟨v, _, hv⟩ := List.mem_map.mp hy
      exact hac (List.cons.inj (hu.trans (eq.trans hv.symm))).1

private def sorted (xs : List Nat) := xs.mergeSort (fun a b => decide (a ≤ b))

private theorem sorted_le (xs : List Nat) : (sorted xs).Pairwise (· ≤ ·) := by
  simpa [sorted] using List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (by intro a b c; simp; omega) (by intro a b; simp; omega) xs

private theorem only_sorted {xs ys : List Nat} (h : ys.Pairwise (· < ·)) (p : ys.Perm xs) :
    ys = sorted xs := by
  exact List.Perm.eq_of_pairwise (fun a b _ _ => Nat.le_antisymm)
    (h.imp (fun h => Nat.le_of_lt h)) (sorted_le xs)
    (p.trans (List.mergeSort_perm _ _).symm)

def coefficient (xs ys : List Nat) : Int :=
  if ys.Pairwise (· < ·) then signedWordCalls ys (xs.map realWord) else 0

private theorem single_term {xs ys : List Nat} (hx : 0 < xs.length)
    (hl : ys.length = xs.length) :
    coefficient xs ys =
      if ys = sorted xs ∧ xs.Nodup then (2 : Int)^(xs.length-1) else 0 := by
  have perm : (sorted xs).Perm xs := List.mergeSort_perm _ _
  by_cases h : ys.Pairwise (· < ·)
  · have nd : ys.Nodup := h.imp (fun h => Nat.ne_of_lt h)
    cases ys with
    | nil => simp at hl; omega
    | cons a as =>
      have same : (a::as).Perm xs ↔ a::as = sorted xs ∧ xs.Nodup :=
        ⟨fun p => ⟨only_sorted h p, p.nodup_iff.mp nd⟩,
         fun eq => eq.1 ▸ perm⟩
      have size : xs.length-1 = as.length := by simp at hl; omega
      simp [coefficient, h, tagged_selector_words a as xs nd hl, same, size]
  · have bad : ¬ (ys = sorted xs ∧ xs.Nodup) := by
      rintro ⟨rfl, nd⟩
      have pair := (sorted_le xs).and (perm.nodup_iff.mpr nd)
      exact h (pair.imp (fun ⟨le, ne⟩ => Nat.lt_of_le_of_ne le ne))
    simp [coefficient, h, bad]

private theorem sum_one (ls : List (List Nat)) (target : List Nat) (c : Int) (nd : ls.Nodup) :
    (ls.map (fun y => if y = target then c else 0)).sum = if target ∈ ls then c else 0 := by
  induction ls with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, tail_unique⟩ := List.nodup_cons.mp nd
    by_cases e : a = target
    · subst a; simp [ih tail_unique, ha]
    · simp [ih tail_unique, e, Ne.symm e]

/-- Sum the oracle responses on all bounded candidate lists and all selectors.
Exactly one sorted witness contributes on a distinct, nonempty input. -/
theorem distinctness_contraction (b : Nat) (xs : List Nat) (hx : 0 < xs.length)
    (bounded : ∀ a ∈ xs, a < b) :
    ((tuples b xs.length).map (coefficient xs)).sum =
      if xs.Nodup then (2 : Int)^(xs.length-1) else 0 := by
  have perm : (sorted xs).Perm xs := List.mergeSort_perm _ _
  have member : sorted xs ∈ tuples b xs.length := (tuple_mem ..).mpr
    ⟨perm.length_eq, fun a ha => bounded a (perm.subset ha)⟩
  have forms := List.map_congr_left (f := coefficient xs) (l := tuples b xs.length)
    (fun y hy => single_term hx ((tuple_mem ..).mp hy).1)
  rw [forms]
  by_cases nd : xs.Nodup
  · simpa [nd, member] using sum_one (tuples b xs.length) (sorted xs) ((2:Int)^(xs.length-1)) (tuple_nodup ..)
  · have sums_zero (l : List (List Nat)) : (l.map (fun _ => (0 : Int))).sum = 0 := by
      induction l with
      | nil => rfl
      | cons a l ih => simp [ih]
    simp [nd, sums_zero]

end CollisionSum
#print axioms CollisionSum.distinctness_contraction
