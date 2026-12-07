import Candidates
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic

open OAI.LinearAlgebra.MatrixExponent Accounting
namespace CollisionCandidate

def wordIndex (w : Nat) : Val (word w) ≃ Fin (2^w) where
  toFun x := ⟨readWord w x,read_lt w x⟩
  invFun i := writeWord w i.val
  left_inv := write_read w
  right_inv i := Fin.ext (read_write w _ i.isLt)

private theorem count_index (xs : List Nat) (a : Nat) :
    (∑ j : Fin xs.length, if xs[j]=a then 1 else 0) = xs.count a := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    change (if b=a then 1 else 0)+(∑ j : Fin xs.length, if xs[j]=a then 1 else 0) = _
    rw [ih]
    by_cases h : b=a <;> simp [h,List.count_cons,Nat.add_comm]

theorem pairs_index (xs : List Nat) :
    (∑ i : Fin xs.length, ∑ j : Fin xs.length, if i<j ∧ xs[i]=xs[j] then 1 else 0) =
      collisionPairs xs := by
  induction xs with
  | nil => simp [collisionPairs]
  | cons a xs ih =>
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have head (j : Fin xs.length) : (if (0 : Fin (xs.length+1))<j.succ ∧ a=xs[j] then 1 else 0) =
        (if a=xs[j] then 1 else 0) := by
      have hj : (0 : Fin (xs.length+1))<j.succ := by change 0<j.val+1; omega
      simp only [hj,true_and]
    have rest (i : Fin xs.length) :
        (∑ j : Fin (xs.length+1), if i.succ<j ∧ xs[i]=(a::xs)[j] then 1 else 0) =
        ∑ j : Fin xs.length, if i<j ∧ xs[i]=xs[j] then 1 else 0 := by
      rw [Fin.sum_univ_succ]
      change (if i.succ<0 ∧ _ then 1 else 0) +
        (∑ j : Fin xs.length, if i.succ<j.succ ∧ xs[i]=xs[j] then 1 else 0) = _
      simp only [Fin.not_lt_zero,false_and,ite_false,Nat.zero_add,Fin.succ_lt_succ_iff]
    change (if (0 : Fin (xs.length+1))<0 ∧ a=a then 1 else 0) +
      (∑ j : Fin xs.length, if (0 : Fin (xs.length+1))<j.succ ∧ a=xs[j] then 1 else 0) +
      (∑ i : Fin xs.length, ∑ j : Fin (xs.length+1), if i.succ<j ∧ xs[i]=(a::xs)[j] then 1 else 0) = _
    simp only [lt_self_iff_false,false_and,ite_false,Nat.zero_add,head,rest,ih,collisionPairs]
    have hc := count_index xs a
    simpa only [eq_comm] using congrArg (fun n => n+collisionPairs xs) hc

/-- One default witness plus exactly one assignment per unordered equal pair. -/
theorem pair_witness_count (w d : Nat) (x : Val (tree w (word d))) :
    (∑ i : Val (word w), ∑ j : Val (word w), if
      (readWord w i = 0 ∧ readWord w j = 0) ∨
      (readWord w i < readWord w j ∧
        (decode w d x)[readWord w i]?.getD 0 = (decode w d x)[readWord w j]?.getD 0)
      then 1 else 0) = 1+collisionPairs (decode w d x) := by
  classical
  let xs := decode w d x
  let e : Val (word w) ≃ Fin xs.length :=
    (wordIndex w).trans (finCongr (decode_length w d x).symm)
  have ev (i : Val (word w)) : (e i).val = readWord w i := rfl
  have index (i : Val (word w)) : xs[readWord w i]?.getD 0 = xs[e i] := by
    rw [← ev i,List.getElem?_eq_getElem (e i).isLt]; rfl
  let z : Fin xs.length := ⟨0,by rw [show xs.length=2^w from decode_length ..]; exact Nat.two_pow_pos _⟩
  have ri (i : Val (word w)) : readWord w i = 0 ↔ e i = z :=
    ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
  let h (i j : Fin xs.length) : Nat := if i<j ∧ xs[i]=xs[j] then 1 else 0
  have term (i j : Val (word w)) :
      (if (readWord w i=0 ∧ readWord w j=0) ∨
          (readWord w i<readWord w j ∧ xs[readWord w i]?.getD 0=xs[readWord w j]?.getD 0)
        then 1 else 0) = (if e i=z ∧ e j=z then 1 else 0) + h (e i) (e j) := by
    simp only [index,ri]
    change (if _ ∨ (e i < e j ∧ _) then _ else _) = _
    by_cases p : e i=z ∧ e j=z
    · simp [p,h,p.1,p.2]
    · by_cases q : e i<e j ∧ xs[e i]=xs[e j] <;> simp only [p,false_or,ite_false,q,ite_true,h,Nat.zero_add] <;> try exact q.2
  change (∑ i : Val (word w), ∑ j : Val (word w), if _ ∨ (_ ∧ xs[_]?.getD 0=xs[_]?.getD 0)
    then 1 else 0) = 1+collisionPairs xs
  simp_rw [term]
  let G (i j : Fin xs.length) := (if i=z ∧ j=z then (1:Nat) else 0) + h i j
  change (∑ i : Val (word w), ∑ j : Val (word w), G (e i) (e j)) = _
  have inner (i : Val (word w)) := e.sum_comp (G (e i))
  simp_rw [inner]
  rw [e.sum_comp (fun i => ∑ j, G i j)]
  unfold G
  simp only [Finset.sum_add_distrib]
  congr 1
  · simp [ite_and]
  · exact pairs_index xs

end CollisionCandidate
#print axioms CollisionCandidate.pair_witness_count
