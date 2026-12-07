import CollisionNetwork
import QueryCompletion
import CollisionSum

open OAI.LinearAlgebra.MatrixExponent
open Accounting

namespace CollisionWiring

/-- Read the actual selector wire bundle. Its first bit controls the first
candidate, and reserving a slot uses its index counted from the end. -/
noncomputable def selectedWords : (ys : List Nat) → List TaggedWord → Val (word ys.length) → List TaggedWord
  | [], zs, _ => zs
  | y::ys, zs, t => selectedWords ys
      ((if t.1 then realWord y else reserveWord ys.length) :: zs) t.2

noncomputable def evenResponse {F : Type} [Field F] (ys : List Nat) (zs : List TaggedWord)
    (t : Val (word ys.length)) : F :=
  if collisionPairs (selectedWords ys zs t) % 2 = 0 then 1 else 0

/-- The physical selector sum in an arbitrary field is the integer list-level
signed contraction cast into that field. -/
theorem mask_sum {F : Type} [Field F] (ys : List Nat) (zs : List TaggedWord) :
    (∑ t : Val (word ys.length),
      wordWeight (fun b => if b then (-1:F) else 1) 1 ys.length t * evenResponse ys zs t) =
      (signedWordCalls ys zs : F) := by
  induction ys generalizing zs with
  | nil =>
    have base : signedWordCalls [] zs = (if collisionPairs zs % 2 = 0 then (1:Int) else 0) := by
      change (if decide (collisionPairs zs % 2 = 0) then _ else _) = _
      simp
    rw [base]
    by_cases h : collisionPairs zs % 2 = 0 <;>
      simp [wordWeight, evenResponse, selectedWords, h]
  | cons y ys ih =>
    change (∑ t : Bool × Val (word ys.length), _) = _
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [List.length_cons, wordWeight, evenResponse, selectedWords, ite_true,
      Bool.false_eq_true, ite_false, one_mul, neg_mul, Finset.sum_neg_distrib,
      signedWordCalls, Int.cast_sub]
    have h0 := ih (reserveWord ys.length :: zs)
    have h1 := ih (realWord y :: zs)
    simp only [evenResponse] at h0 h1
    rw [h0,h1]
    ring

end CollisionWiring
#print axioms CollisionWiring.mask_sum

namespace CollisionWiring

/-- One theorem now combines the selector network's word type, the signed
identity and the enumeration of every candidate tuple. -/
theorem field_contraction {F : Type} [Field F] (b : Nat) (xs : List Nat)
    (hx : 0 < xs.length) (bound : ∀ a ∈ xs, a < b) :
    ((CollisionSum.tuples b xs.length).map (fun ys =>
      if ys.Pairwise (· < ·) then
        ∑ t : Val (word ys.length),
          wordWeight (fun bit => if bit then (-1:F) else 1) 1 ys.length t *
          evenResponse ys (xs.map realWord) t
      else 0)).sum = if xs.Nodup then (2 : F)^(xs.length-1) else 0 := by
  simp_rw [mask_sum]
  have cast_sum (ls : List (List Nat)) :
      (ls.map (fun ys => if ys.Pairwise (· < ·) then
        (signedWordCalls ys (xs.map realWord) : F) else 0)).sum =
        (((ls.map (CollisionSum.coefficient xs)).sum : Int) : F) := by
    induction ls with
    | nil => simp
    | cons y l ih =>
      by_cases hy : y.Pairwise (· < ·) <;>
        simp [ih, CollisionSum.coefficient, hy]
  rw [cast_sum, CollisionSum.distinctness_contraction b xs hx bound]
  by_cases h : xs.Nodup <;> simp [h]

end CollisionWiring
#print axioms CollisionWiring.field_contraction

namespace CollisionWiring

/-- The candidate half of the oracle pins, in their physical order. -/
noncomputable def chosenWords : (ys : List Nat) → Val (word ys.length) → List TaggedWord
  | [], _ => []
  | y::ys, t => (if t.1 then realWord y else reserveWord ys.length) :: chosenWords ys t.2

theorem chosen_perm (ys : List Nat) (zs : List TaggedWord) (t : Val (word ys.length)) :
    (selectedWords ys zs t).Perm (zs ++ chosenWords ys t) := by
  induction ys generalizing zs with
  | nil => simp [selectedWords, chosenWords]
  | cons y ys ih =>
    let next := if t.1 then realWord y else reserveWord ys.length
    change (selectedWords ys (next :: zs) t.2).Perm (zs ++ next :: chosenWords ys t.2)
    exact (ih (next :: zs) t.2).trans List.perm_middle.symm

theorem ordered_oracle {F : Type} [Field F] (ys : List Nat) (zs : List TaggedWord)
    (t : Val (word ys.length)) :
    evenResponse (F := F) ys zs t =
      if collisionPairs (zs ++ chosenWords ys t) % 2 = 0 then 1 else 0 := by
  haveI := Accounting.taggedWordLawfulBEq
  unfold evenResponse
  rw [collisionPairs_perm (chosen_perm ys zs t)]

end CollisionWiring
#print axioms CollisionWiring.ordered_oracle

namespace CollisionWiring

/-- Dropping the signs loses the answer on a physical, power-of-two input.
All sixteen selector assignments for the same sorted candidate accept. -/
theorem all_selectors_false_positive :
    (∀ t : Val (word 4), evenResponse (F := Rat) [0,1,2,3]
      ([0,0,1,1].map realWord) t = 1) ∧
    signedWordCalls [0,1,2,3] ([0,0,1,1].map realWord) = 0 ∧
    ¬ ([0,0,1,1] : List Nat).Nodup := by
  refine ⟨?_, by decide, by decide⟩
  rintro ⟨a,b,c,d,u⟩
  cases u
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end CollisionWiring
#print axioms CollisionWiring.all_selectors_false_positive

namespace CollisionWiring.Layout
open scoped Classical

/-- Eliminate the sum over proposed query pins for any oracle weight. The
sum ranges over physical assignments agreeing with the visible prefix. -/
theorem sum_query {F : Type} [Field F] {m d : Nat} (hm : 0 < m)
    (x : Fin (width m d) → Bool) (weight : (Fin (width m d) → Bool) → F) :
    (∑ y : Fin (width m d) → Bool, if
      (∀ i : Fin (width m d), i.val < queryBase m d → x i = y i) ∧
        (flat m d hm).Consistent m d y then weight y else 0) =
    if (flat m d hm).Ordered m d x then weight (complete m d hm x) else 0 := by
  classical
  let z := complete m d hm x
  have hz : ∀ i : Fin (width m d), i.val < queryBase m d → x i = z i := by
    intro i hi; simp [z, complete, hi]
  have equivalent (y : Fin (width m d) → Bool) :
      ((∀ i : Fin (width m d), i.val < queryBase m d → x i = y i) ∧
        (flat m d hm).Consistent m d y) ↔ y = z ∧ (flat m d hm).Ordered m d x := by
    constructor
    · rintro ⟨visible, valid⟩
      have eq := unique_extension hm x y visible valid
      exact ⟨eq.symm, (complete_accepts_iff hm x).mp (eq.symm ▸ valid)⟩
    · rintro ⟨rfl, sorted⟩
      exact ⟨hz, (complete_accepts_iff hm x).mpr sorted⟩
  simp_rw [equivalent]
  by_cases sorted : (flat m d hm).Ordered m d x <;> simp [sorted, z]

end CollisionWiring.Layout
#print axioms CollisionWiring.Layout.sum_query
