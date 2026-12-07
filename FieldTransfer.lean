import CircuitSlots
import CollisionNetwork

open OAI.LinearAlgebra.MatrixExponent CircuitLowerBound CollisionWiring
open scoped Classical
namespace CollisionCandidate

theorem assign_sum {R : Type} [AddCommMonoid R] (a : Wire) (f : Val a → R) :
    ((assignments a).map f).sum = ∑ x : Val a, f x := by
  classical
  have e : (Finset.univ : Finset (Val a)) =
      ⟨(assignments a : Multiset (Val a)), assignments_unique a⟩ := by
    ext x
    exact iff_of_true (Finset.mem_univ _) (all_assignments a x)
  rw [e]
  rfl

private theorem cast_sum {R : Type} [Ring R] {α : Type} (l : List α) (f : α → Int) :
    (((l.map f).sum : Int) : R) = (l.map (fun x => (f x : R))).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private theorem selector_weight {F : Type} [Field F] (m : Nat) (t : Val (word m)) :
    wordWeight (fun b => if b then (-1:F) else 1) 1 m t = (sign m t : F) := by
  induction m with
  | zero => simp [wordWeight,sign]
  | succ m ih => cases h : t.1 <;> simp [wordWeight,sign,h,ih]

/-- The published trivalent model contracts the same pins as the integer proof. -/
theorem physical_field_sum {F : Type} [Field F] (w d : Nat) (hd : 0<d)
    (fits : 2^w ≤ 2^d) (x : Val (dataWire w d)) :
    (∑ t : Val (.pair (hiddenWire w d) (queryWire w d)),
      (if (Layout.flat (2^w) d (Nat.two_pow_pos _)).Consistent (2^w) d
        (inp _ (pinSlot w d hd) (x,t)) then (1:F) else 0) *
      ((sign (2^w) t.1.2 : F) * (oracle (w+1) (d+2) t.2 : F))) =
    if (flatten w x).Nodup then (2:F)^(2^w-1) else 0 := by
  classical
  let m := 2^w
  let V (y : Val (dataWire w d)) (u : Val (word m)) (q : Val (queryWire w d)) : Int :=
    if (Layout.flat m d (Nat.two_pow_pos _)).Consistent m d
      (pinArray w d x y (maskFor w d y u) q) then oracle (w+1) (d+2) q else 0
  let S (y : Val (dataWire w d)) (u : Val (word m)) :=
    ((assignments (queryWire w d)).map (V y u)).sum
  let T (y : Val (dataWire w d)) :=
    ((assignments (word m)).map (fun u => sign m u * S y u)).sum
  have h : ((assignments (dataWire w d)).map T).sum =
      (if (flatten w x).Nodup then (2:Int)^(m-1) else 0) := grouped_checker_contraction w d fits x
  have cast_native (a : Wire) (f : Val a → Int) :
      ((((assignments a).map f).sum : Int) : F) = ∑ t : Val a,(f t : F) :=
    (cast_sum _ _).trans (assign_sum a _)
  have rhs : (((if (flatten w x).Nodup then (2:Int)^(m-1) else 0):Int):F) =
      (if (flatten w x).Nodup then (2:F)^(m-1) else 0) := by
    by_cases H : (flatten w x).Nodup <;> simp [H]
  apply Eq.trans _ rhs
  rw [← h,cast_native,Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro y _
  change _ = (((((assignments (word m)).map (fun u => sign m u * S y u)).sum):Int):F)
  rw [cast_native]
  apply Finset.sum_congr rfl; intro u _
  rw [Int.cast_mul]
  change _ = (sign m u : F) * (((((assignments (queryWire w d)).map (V y u)).sum):Int):F)
  rw [cast_native,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro q _
  change (if _ then (1:F) else 0)*((sign m u:F)*(oracle (w+1) (d+2) q:F)) =
    (sign m u:F)*(V y u q:F)
  rw [inp_pinSlot]
  unfold V
  split <;> simp

/-- Exact residue semantics, with every bit assignment of the hidden wire counted once. -/
def WitnessComputes (F : Type) [Field F] {n : Nat} (a b : Wire)
    (ι : Fin n → slots (.pair a b)) (C : Circuit n) (f : Val a → F) : Prop :=
  ∀ x, (∑ y : Val b, if C.eval (inp _ ι (x,y)) then (1:F) else 0) = f x

theorem witness_network {F : Type} [Field F] {a b : Wire} {n : Nat}
    (ι : Fin n → slots (.pair a b)) (C : Circuit n) {f : Val a → F}
    (hc : WitnessComputes F a b ι C f) :
    ∃ v ≤ wd a + 3*wd b + 6*C.size+4, Net F a .unit (fun x _ => f x) v := by
  obtain ⟨v,hv,N⟩ := circuit_net (F:=F) (.pair a b) ι C
  obtain ⟨u,hu,U⟩ := DNet.discard F b
  refine ⟨v+wd b+u, ?_, ?_⟩
  · change v + wd b + u ≤ _
    simp only [wd] at hv
    omega
  · have R := (Net.curry (k:=fun x y => if C.eval (inp (.pair a b) ι (x,y)) then (1:F) else 0) N).comp U
    simp only [ite_true,mul_one] at R
    convert R using 1
    funext x z
    exact (hc x).symm

private theorem weights {F : Type} [Field F] (w d : Nat) :
    ∃ s ≤ wd (dataWire w d) + 2^w + 1,
      Net F (hiddenWire w d) .unit (fun z _ => (sign (2^w) z.2 : F)) s := by
  obtain ⟨v,hv,N⟩ := DNet.discard F (dataWire w d)
  have M := wordWeight_net (fun b => if b then (-1:F) else 1) 1 (2^w)
  refine ⟨v+(2^w+1), by omega, ?_⟩
  simpa only [ite_true,one_mul,selector_weight] using ((N.par M).post (Rewire.unit' .unit))

theorem transfer_size {F : Type} [Field F] (two : (2:F) ≠ 0) (w d : Nat)
    (hd : 2 ≤ d) (fits : 2^w ≤ 2^d) {e : Nat}
    (Q : Net F (queryWire w d) .unit (fun q _ => (oracle (w+1) (d+2) q : F)) e) :
    ∃ v ≤ wd (allWires w d) + 6*(3+38*(2^w*d)) + 4 +
      wd (.pair (hiddenWire w d) (queryWire w d)) + (wd (dataWire w d) + 2^w+1+e)+1,
      Net F (dataWire w d) .unit (fun x _ => if (flatten w x).Nodup then 1 else 0) v := by
  obtain ⟨s,hs,S⟩ := weights (F:=F) w d
  have hd' : 0 < d := by omega
  obtain ⟨v,hv,N⟩ := (Layout.flat (2^w) d (Nat.two_pow_pos _)).weighted_pin_network
    (2^w) d hd (dataWire w d) (hiddenWire w d) (queryWire w d) (pinSlot w d hd') S Q
  have scalar := Net.table (F:=F) .unit .unit (fun _ _ => ((2:F)^(2^w-1))⁻¹) (by decide)
  refine ⟨v+1, by dsimp only [allWires] at *; omega, ?_⟩
  have R := N.comp scalar
  convert R using 1
  funext x u
  simp only [Fintype.sum_unique, physical_field_sum w d hd' fits]
  by_cases h : (flatten w x).Nodup <;> simp [h,two]

end CollisionCandidate
#print axioms CollisionCandidate.transfer_size
