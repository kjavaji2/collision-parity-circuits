import Mathlib.Algebra.Field.ZMod
import FieldTransfer
import PairLookup
import ParityWitnessCount

open OAI.LinearAlgebra.MatrixExponent CircuitLowerBound CollisionWiring Accounting
open scoped Classical
namespace CollisionCandidate

private theorem read_digit (d : Nat) (x : Val (word d)) (i : Fin d) :
    wget d x i = (readWord d x).testBit i.val := by
  simpa only [write_read] using word_pin d (readWord d x) i

private theorem read_prefix (f g : Nat → Bool) (d : Nat) (h : ∀ k<d, f k=g k) :
    Formula.word f d = Formula.word g d := by
  induction d with
  | zero => rfl
  | succ k ih => simp only [Formula.word,h k (by omega),ih (fun j hj=>h j (by omega))]

private theorem digits_iff (a b d : Nat) (ha : a < 2^d) (hb : b < 2^d) :
    (∀ k<d, a.testBit k=b.testBit k) ↔ a=b := by
  refine ⟨fun h => ?_,fun e _ _ => e ▸ rfl⟩
  simpa only [formula_reads_nat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using
    read_prefix a.testBit b.testBit d h

/-- An actual unrestricted fan-in-two circuit, two binary addresses as its complete
witness interface, exact residue in F₂, and an all-width gate bound. -/
theorem parity_upper (w d : Nat) (hw : 0<w) :
    let a := dataWire w d
    let b := Wire.pair (word w) (word w)
    ∃ (n : Nat) (ι : Fin n ≃ slots (.pair a b)) (C : Circuit n),
      C.size ≤ 12 + 12*w + 12*(2^w*d) ∧
      WitnessComputes (ZMod 2) a b ι C (fun x => (oracle w d x : ZMod 2)) := by
  classical
  let B := Wire.pair (dataWire w d) (.pair (word w) (word w))
  let n := Fintype.card (slots B)
  let e : slots B ≃ Fin n := Fintype.equivFin _
  let p := e (.inr (.inl (wslot w ⟨0,hw⟩)))
  let a : Nat → Fin n := fun k => if hk : k<w then e (.inr (.inl (wslot w ⟨k,hk⟩))) else p
  let b : Nat → Fin n := fun k => if hk : k<w then e (.inr (.inr (wslot w ⟨k,hk⟩))) else p
  let row : Nat → Nat → Fin n := fun j k => if hj : j<2^w then
    if hk : k<d then e (.inl (tslot w ⟨j,hj⟩ (wslot d ⟨k,hk⟩))) else p else p
  let C := (PairLookup.verifier p a b row w d).compile
  refine ⟨n,e.symm,C,PairLookup.verifier_size ..,?_⟩
  intro x
  have check (i j : Val (word w)) :
      C.eval (inp B e.symm (x,i,j)) = true ↔
        (readWord w i=0 ∧ readWord w j=0) ∨ (readWord w i<readWord w j ∧
          valueAt (decode w d x) (readWord w i)=valueAt (decode w d x) (readWord w j)) := by
    let X := inp B e.symm (x,i,j)
    have bitA (k : Nat) (hk : k<w) : X (a k) = (readWord w i).testBit k := by
      simp only [X,a,dite_eq_left hk,inp,Equiv.symm_apply_apply]
      exact (bits_wslot w i _).trans (read_digit w i _)
    have bitB (k : Nat) (hk : k<w) : X (b k) = (readWord w j).testBit k := by
      simp only [X,b,dite_eq_left hk,inp,Equiv.symm_apply_apply]
      exact (bits_wslot w j _).trans (read_digit w j _)
    have addrA : Formula.word (X ∘ a) w = readWord w i := by
      rw [read_prefix (X ∘ a) (readWord w i).testBit w bitA,formula_reads_nat,Nat.mod_eq_of_lt (read_lt ..)]
    have addrB : Formula.word (X ∘ b) w = readWord w j := by
      rw [read_prefix (X ∘ b) (readWord w j).testBit w bitB,formula_reads_nat,Nat.mod_eq_of_lt (read_lt ..)]
    have bitRow (l : Fin (2^w)) (k : Nat) (hk : k<d) :
        X (row l.val k) = (valueAt (decode w d x) l.val).testBit k := by
      simp only [row,X,dite_eq_left l.isLt,dite_eq_left hk,inp,Equiv.symm_apply_apply]
      rw [tree_value w d x l]
      exact (bits_tslot w x l _).trans ((bits_wslot d _ _).trans (read_digit d _ _))
    let I : Fin (2^w) := ⟨readWord w i,read_lt ..⟩
    let J : Fin (2^w) := ⟨readWord w j,read_lt ..⟩
    have hi : valueAt (decode w d x) I.val < 2^d := by rw [tree_value]; exact read_lt ..
    have hj : valueAt (decode w d x) J.val < 2^d := by rw [tree_value]; exact read_lt ..
    have rows : (∀ k<d, X (row I.val k)=X (row J.val k)) ↔
        valueAt (decode w d x) I.val=valueAt (decode w d x) J.val := by
      rw [← digits_iff _ _ _ hi hj]
      exact forall_congr' (fun k => forall_congr' (fun hk => by rw [bitRow I k hk,bitRow J k hk]))
    change (PairLookup.verifier p a b row w d).compile.eval X = true ↔ _
    rw [PairLookup.verifier_eval]
    dsimp only
    rw [addrA,addrB,rows]
  have point (i j : Val (word w)) :
      (if C.eval (inp B e.symm (x,i,j)) then 1 else 0) =
      (if (readWord w i=0 ∧ readWord w j=0) ∨ (readWord w i<readWord w j ∧
          valueAt (decode w d x) (readWord w i)=valueAt (decode w d x) (readWord w j))
        then (1:Nat) else 0) := if_congr (check i j) rfl rfl
  have count := pair_witness_count w d x
  change (∑ i : Val (word w), ∑ j : Val (word w), if _ ∨ (_ ∧ valueAt _ _=valueAt _ _)
    then 1 else 0) = _ at count
  simp_rw [← point] at count
  have cast := congrArg (fun k : Nat => (k : ZMod 2)) count
  simp only [Nat.cast_sum,Nat.cast_add,Nat.cast_one,apply_ite,Nat.cast_zero] at cast
  rw [Fintype.sum_prod_type,cast]
  unfold oracle
  have z := ZMod.natCast_mod (collisionPairs (decode w d x)) 2
  rcases (show collisionPairs (decode w d x)%2=0 ∨ collisionPairs (decode w d x)%2=1 by omega) with h|h <;>
    rw [← z,h] <;> simp [h] <;> decide

end CollisionCandidate
#print axioms CollisionCandidate.parity_upper
