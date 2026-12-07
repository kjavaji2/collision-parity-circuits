import FlatQuery

open OAI.LinearAlgebra.MatrixExponent CircuitLowerBound
open CollisionWiring.Layout
namespace CollisionCandidate

abbrev dataWire (w d : Nat) := tree w (word d)
abbrev queryWire (w d : Nat) := dataWire (w+1) (d+2)
abbrev hiddenWire (w d : Nat) := Wire.pair (dataWire w d) (word (2^w))
abbrev allWires (w d : Nat) := Wire.pair (dataWire w d) (.pair (hiddenWire w d) (queryWire w d))

/-- The row-major bit address of a word tree. -/
def gridSlot (w d : Nat) (hd : 0 < d) (offset : Nat) : slots (dataWire w d) :=
  tslot w ⟨offset / d % (2^w), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    (wslot d ⟨offset % d, Nat.mod_lt _ hd⟩)

theorem tree_value (w d : Nat) (x : Val (dataWire w d)) (j : Fin (2^w)) :
    valueAt (decode w d x) j.val = readWord d (tleaf w x j) := by
  simp [valueAt, decode, flatten_eq_ofFn, List.getElem?_eq_getElem, j.isLt, List.getElem_ofFn]

theorem grid_bits (w d : Nat) (hd : 0 < d) (x : Val (dataWire w d)) (i : Nat)
    (hi : i < 2^w*d) : bits (dataWire w d) x (gridSlot w d hd i) =
    (valueAt (decode w d x) (i/d)).testBit (i%d) := by
  have jlt : i/d < 2^w := (Nat.div_lt_iff_lt_mul hd).mpr hi
  let j : Fin (2^w) := ⟨i/d,jlt⟩
  let k : Fin d := ⟨i%d,Nat.mod_lt _ hd⟩
  have leaf : bits (dataWire w d) x (gridSlot w d hd i) = wget d (tleaf w x j) k := by
    simp only [gridSlot, Nat.mod_eq_of_lt jlt, bits_tslot, bits_wslot]; rfl
  rw [leaf, tree_value w d x j]
  have h := word_pin d (readWord d (tleaf w x j)) k
  simpa only [write_read] using h

def pinSlot (w d : Nat) (hd : 0 < d) (i : Fin (width (2^w) d)) : slots (allWires w d) :=
  let m := 2^w
  if i.val < m*d then .inl (gridSlot w d hd i.val)
  else if i.val < 2*(m*d) then .inr (.inl (.inl (gridSlot w d hd (i.val-m*d))))
  else if i.val < queryBase m d then
    .inr (.inl (.inr (wslot m ⟨(i.val-2*(m*d)) % m, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)))
  else .inr (.inr (gridSlot (w+1) (d+2) (by omega) (i.val-queryBase m d)))

private theorem mask_read {n m : Nat} (h : n=m) (u : Val (word m)) (j : Nat) (hj : j<m) :
    selectorAt (h.symm ▸ u : Val (word n)) j = wget m u ⟨j,hj⟩ := by subst n; simp [selectorAt,hj]

private theorem bits_left (a b : Wire) (x : Val a) (y : Val b) (p : slots a) :
    bits (.pair a b) (x,y) (.inl p) = bits a x p := rfl

private theorem bits_right (a b : Wire) (x : Val a) (y : Val b) (p : slots b) :
    bits (.pair a b) (x,y) (.inr p) = bits b y p := rfl

/-- The slot reader of the published circuit-to-network translation is exactly the checker input. -/
theorem inp_pinSlot (w d : Nat) (hd : 0 < d) (x y : Val (dataWire w d))
    (u : Val (word (2^w))) (q : Val (queryWire w d)) :
    inp (allWires w d) (pinSlot w d hd) (x,(y,u),q) = pinArray w d x y (maskFor w d y u) q := by
  funext i
  have physical := i.isLt
  change i.val < 2*((2^w)*d)+(2^w)+2*(2^w)*(d+2) at physical
  by_cases h₁ : i.val < (2^w)*d
  · simp only [inp,pinSlot,pinArray,flatRead,allWires,hiddenWire,bits_left,bits_right,ite_eq_left h₁]
    exact grid_bits w d hd x i.val h₁
  by_cases h₂ : i.val < 2*((2^w)*d)
  · have off : i.val-(2^w)*d < (2^w)*d := by omega
    simp only [inp,pinSlot,pinArray,flatRead,allWires,hiddenWire,bits_left,bits_right,ite_eq_right h₁,ite_eq_left h₂]
    exact grid_bits w d hd y _ off
  by_cases h₃ : i.val < queryBase (2^w) d
  · have off : i.val-2*((2^w)*d) < (2^w) := by unfold queryBase at h₃; omega
    simp only [inp,pinSlot,pinArray,flatRead,allWires,hiddenWire,bits_left,bits_right,ite_eq_right h₁,ite_eq_right h₂,ite_eq_left h₃]
    change bits (word (2^w)) u (wslot (2^w) _) = selectorAt (maskFor w d y u) _
    unfold maskFor
    rw [bits_wslot, mask_read (decode_length w d y) u _ off]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt off)
  · have off : i.val-queryBase (2^w) d < 2^(w+1)*(d+2) := by
      rw [Nat.pow_succ, Nat.mul_comm (2^w) 2]
      change i.val-(2*((2^w)*d)+(2^w)) < 2*(2^w)*(d+2)
      unfold queryBase at h₃
      omega
    simp only [inp,pinSlot,pinArray,flatRead,allWires,hiddenWire,bits_left,bits_right,ite_eq_right h₁,ite_eq_right h₂,ite_eq_right h₃]
    exact grid_bits (w+1) (d+2) (by omega) q _ off

end CollisionCandidate
