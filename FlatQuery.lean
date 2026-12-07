import GroupedQuery
import QueryCompletion

open OAI.LinearAlgebra.MatrixExponent Accounting CollisionWiring
open CollisionWiring.Layout
namespace CollisionCandidate

/-- A total address accessor. All proof consumers provide an in-range address. -/
def valueAt (xs : List Nat) (j : Nat) : Nat := xs[j]?.getD 0

private theorem value_eq {xs : List Nat} {j : Nat} (hj : j < xs.length) :
    valueAt xs j = xs[j] := by simp [valueAt, List.getElem?_eq_getElem hj]

def selectorAt {m : Nat} (s : Val (word m)) (j : Nat) : Bool :=
  if hj : j < m then CircuitLowerBound.wget m s ⟨j,hj⟩ else false

theorem reserve_bits {d n : Nat} (hn : n < 2^d) (k : Nat) :
    (2^d+n).testBit k = (if k < d then n.testBit k else decide (k=d)) := by
  by_cases lo : k < d
  · have e := Nat.testBit_mod_two_pow (2^d+n) d k
    simpa [lo, Nat.add_mod, Nat.mod_eq_of_lt hn] using e.symm
  · by_cases eq : k = d
    · subst k
      have hdiv : (2^d+n)/2^d = 1 := by
        rw [Nat.add_div_left _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hn]
      simp [Nat.testBit_eq_decide_div_mod_eq, hdiv]
    · have gap : d+1 ≤ k := by omega
      have bound := Nat.pow_le_pow_right (by decide : 0 < 2) gap
      rw [Nat.pow_succ] at bound
      rw [Nat.testBit_lt_two_pow (by omega)]
      simp [eq,lo]

private theorem real_bits {d n : Nat} (hn : n < 2^d) (k : Nat) :
    n.testBit k = (if k < d then n.testBit k else false) := by
  split
  · rfl
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))

theorem chosen_at (d : Nat) (ys : List Nat) (t : Val (word ys.length)) (j : Nat) (hj : j < ys.length) :
    valueAt ((chosenWords ys t).map (code d)) j =
      if selectorAt t j then valueAt ys j else 2^d+(ys.length-1-j) := by
  induction ys generalizing j with
  | nil => simp at hj
  | cons y ys ih =>
    cases j with
    | zero =>
      cases h : t.1 <;> simp [selectorAt, CircuitLowerBound.wget, chosenWords, valueAt,
        h, code, realWord, reserveWord]
    | succ j =>
      have jlt : j < ys.length := by simp at hj; omega
      have step := ih t.2 j jlt
      simp only [chosenWords, List.map_cons, valueAt, List.getElem?_cons_succ] at step ⊢
      simpa [selectorAt, hj, jlt, CircuitLowerBound.wget,
        show ys.length-(j+1) = ys.length-1-j by omega] using step

/-- Place each word's least significant bit at its first physical address. -/
def flatRead (m d : Nat) (orig cand : Nat → Nat) (sel : Nat → Bool) (q : Nat → Nat)
    (i : Fin (width m d)) : Bool :=
  if i.val < m*d then (orig (i.val / d)).testBit (i.val % d)
  else if i.val < 2*(m*d) then (cand ((i.val-m*d)/d)).testBit ((i.val-m*d)%d)
  else if i.val < queryBase m d then sel (i.val-2*(m*d))
  else (q ((i.val-queryBase m d)/(d+2))).testBit ((i.val-queryBase m d)%(d+2))

private theorem in_block {j m k d : Nat} (hj : j < m) (hk : k < d) : j*d+k < m*d := by
  have h := Nat.mul_le_mul_right d (show j+1 ≤ m by omega)
  rw [Nat.succ_mul] at h; omega

private theorem block_div {j k d : Nat} (hk : k < d) : (j*d+k)/d = j := by
  rw [Nat.mul_comm j, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, Nat.add_zero]

private theorem block_mod {j k d : Nat} (hk : k < d) : (j*d+k)%d = k := by
  simp [Nat.add_mod, Nat.mod_eq_of_lt hk]

theorem flat_readback {m d : Nat} (hm : 0 < m) (o c : Nat → Nat) (s : Nat → Bool) (q : Nat → Nat) :
    let a := flat m d hm
    let f := flatRead m d o c s q
    (∀ j < m, ∀ k < d, f (a.original j k) = (o j).testBit k ∧ f (a.candidate j k) = (c j).testBit k) ∧
    (∀ j < m, f (a.select j) = s j) ∧
    (∀ j < 2*m, ∀ k < d+2, f (a.query j k) = (q j).testBit k) := by
  dsimp only
  constructor
  · intro j hj k hk
    obtain ⟨ao,ac⟩ := (flat_addresses hm).1 j hj k hk
    have h := in_block hj hk
    have lt : m*d+j*d+k < 2*(m*d) := by omega
    simp [flatRead, ao, ac, h, lt, show ¬ m*d+j*d+k < m*d by omega,
      show m*d+j*d+k-m*d=j*d+k by omega, block_div hk, block_mod hk]
  constructor
  · intro j hj
    have a := (flat_addresses hm (d:=d)).2.1 j hj
    simp [flatRead, a, queryBase, show 2*(m*d)+j < 2*(m*d)+m by omega,
      show ¬ 2*(m*d)+j < m*d by omega, show ¬ 2*(m*d)+j < 2*(m*d) by omega]
  · intro j hj k hk
    have a := (flat_addresses hm).2.2 j hj k hk
    have pos : 2*(m*d)+m ≤ 2*(m*d)+m+j*(d+2)+k := by omega
    simp [flatRead, a, queryBase, show ¬ 2*(m*d)+m+j*(d+2)+k < m*d by omega,
      show ¬ 2*(m*d)+m+j*(d+2)+k < 2*(m*d) by omega, Nat.not_lt.mpr pos,
      show 2*(m*d)+m+j*(d+2)+k-(2*(m*d)+m)=j*(d+2)+k by omega, block_mod hk, block_div hk]

end CollisionCandidate

namespace CollisionCandidate

def pinArray (w d : Nat) (x y : Val (tree w (word d))) (t : Val (word (decode w d y).length))
    (q : Val (tree (w+1) (word (d+2)))) :=
  flatRead (2^w) d (valueAt (decode w d x)) (valueAt (decode w d y)) (selectorAt t)
    (valueAt (decode (w+1) (d+2) q))

private theorem query_halves (w d : Nat) (h : 2^w ≤ 2^d) (x y : Val (tree w (word d)))
    (t : Val (word (decode w d y).length)) :
    decode (w+1) (d+2) (query w d x y t) =
    decode w d x ++ (chosenWords (decode w d y) t).map (code d) := by
  rw [decode_query w d h]
  simp [List.map_map, Function.comp_def, realWord, code]

/-- Every bit of the native oracle query agrees with the existing flat completion,
even if all proposed query bits in the input are wrong. -/
theorem completed_bits (w d : Nat) (h : 2^w ≤ 2^d) (x y : Val (tree w (word d)))
    (t : Val (word (decode w d y).length)) (q : Val (tree (w+1) (word (d+2))))
    (j k : Nat) (hj : j < 2^w) (hk : k < d+2) (second : Bool) :
    let m := 2^w
    let a := flat m d (Nat.two_pow_pos w)
    let index := if second then m+j else j
    complete m d (Nat.two_pow_pos w) (pinArray w d x y t q) (a.query index k) =
      (valueAt (decode (w+1) (d+2) (query w d x y t)) index).testBit k := by
  dsimp only
  rw [complete_query (Nat.two_pow_pos w) _ hj hk second, query_halves w d h]
  let m := 2^w
  let a := flat m d (Nat.two_pow_pos w)
  let f := pinArray w d x y t q
  have rd := flat_readback (d:=d) (Nat.two_pow_pos w) (valueAt (decode w d x)) (valueAt (decode w d y))
    (selectorAt t) (valueAt (decode (w+1) (d+2) q))
  have hx : j < (decode w d x).length := by rwa [decode_length]
  have hy : j < (decode w d y).length := by rwa [decode_length]
  have xb : valueAt (decode w d x) j < 2^d := by rw [value_eq hx]; exact decode_bound _ _ _ _ (List.getElem_mem _)
  have yb : valueAt (decode w d y) j < 2^d := by rw [value_eq hy]; exact decode_bound _ _ _ _ (List.getElem_mem _)
  have rb : m-1-j < 2^d := by dsimp [m]; omega
  have left : valueAt (decode w d x ++ (chosenWords (decode w d y) t).map (code d)) j =
      valueAt (decode w d x) j := by simp [valueAt, List.getElem?_append_left hx]
  have right : valueAt (decode w d x ++ (chosenWords (decode w d y) t).map (code d)) (m+j) =
      if selectorAt t j then valueAt (decode w d y) j else 2^d+(m-1-j) := by
    have big : (decode w d x).length ≤ m+j := by rw [decode_length]; dsimp [m]; omega
    simp only [valueAt, List.getElem?_append_right big, decode_length]
    change valueAt ((chosenWords (decode w d y) t).map (code d)) (m+j-m) = _
    rw [show m+j-m=j by omega, chosen_at d _ _ j hy]
    split <;> simp [valueAt,decode_length,m]
  cases second
  · simp only [Bool.false_eq_true, ite_false, left]
    by_cases lo : k < d
    · exact (by simpa [Layout.bitValue, lo, pinArray] using (rd.1 j hj k lo).1)
    · simpa [Layout.bitValue, lo] using (real_bits xb k).symm
  · simp only [ite_true]
    rw [right]
    have sel : f (a.select j) = selectorAt t j := rd.2.1 j hj
    change a.bitValue f m d j k true = _
    have cbit (lo : k < d) : f (a.candidate j k) = (valueAt (decode w d y) j).testBit k := (rd.1 j hj k lo).2
    cases b : selectorAt t j <;> by_cases lo : k < d
    · simp [Layout.bitValue, sel, b, lo, reserve_bits rb k]
    · simp [Layout.bitValue, sel, b, lo, reserve_bits rb k]
    · simpa [Layout.bitValue, sel, b, lo] using cbit lo
    · simpa [Layout.bitValue, sel, b, lo] using (real_bits yb k).symm

end CollisionCandidate

namespace CollisionCandidate

private theorem adjacent_order (xs : List Nat) :
    (∀ j < xs.length, 0 < j → valueAt xs (j-1) < valueAt xs j) ↔ xs.Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro steps i j hi hj hij
    have result (j : Nat) (hj : j < xs.length) (hij : i < j) : valueAt xs i < valueAt xs j := by
      induction j with
      | zero => omega
      | succ k ih =>
        have last := steps (k+1) hj (by omega)
        simp only [Nat.add_one_sub_one] at last
        by_cases e : i=k
        · simpa [e] using last
        · exact Nat.lt_trans (ih (by omega) (by omega)) last
    simpa only [value_eq hi, value_eq hj] using result j hj hij
  · intro all j hj pos
    have hprev : j-1 < xs.length := by omega
    simpa only [value_eq hprev, value_eq hj] using all (j-1) j hprev hj (by omega)

private theorem word_congr' (f g : Nat → Bool) (d : Nat) (h : ∀ k < d, f k = g k) :
    Formula.word f d = Formula.word g d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [Formula.word, h d (by omega), ih (fun k hk => h k (by omega))]

private theorem native_ext (w d : Nat) (a b : Val (tree w (word d)))
    (same : ∀ i < 2^w, ∀ k < d,
      (valueAt (decode w d a) i).testBit k = (valueAt (decode w d b) i).testBit k) : a=b := by
  have eq : decode w d a = decode w d b := by
    apply List.ext_getElem
    · rw [decode_length,decode_length]
    · intro i ha hb
      have f := word_congr' _ _ d (same i (by rwa [← decode_length w d a]))
      have ab := decode_bound w d a _ (List.getElem_mem ha)
      have bb := decode_bound w d b _ (List.getElem_mem hb)
      simpa only [formula_reads_nat, value_eq ha, value_eq hb, Nat.mod_eq_of_lt ab,
        Nat.mod_eq_of_lt bb] using f
  simpa only [encode_decode] using congrArg (encode w d) eq

/-- The existing flat checker accepts one proposed grouped query on a sorted
candidate and none on an unsorted candidate. All bits belong to their native widths. -/
theorem consistent_native (w d : Nat) (fits : 2^w ≤ 2^d) (x y : Val (tree w (word d)))
    (t : Val (word (decode w d y).length)) (q : Val (tree (w+1) (word (d+2)))) :
    (flat (2^w) d (Nat.two_pow_pos w)).Consistent (2^w) d (pinArray w d x y t q) ↔
    q = query w d x y t ∧ (decode w d y).Pairwise (· < ·) := by
  let m := 2^w
  let a := flat m d (Nat.two_pow_pos w)
  let f := pinArray w d x y t q
  let want := query w d x y t
  have reads := flat_readback (d:=d) (Nat.two_pow_pos w) (valueAt (decode w d x))
    (valueAt (decode w d y)) (selectorAt t) (valueAt (decode (w+1) (d+2) q))
  have candidate (j : Nat) (hj : j < m) :
      Formula.word (f ∘ a.candidate j) d = valueAt (decode w d y) j := by
    have b : valueAt (decode w d y) j < 2^d := by
      rw [value_eq (by rwa [decode_length])]
      exact decode_bound _ _ _ _ (List.getElem_mem _)
    rw [word_congr' (f ∘ a.candidate j) (valueAt (decode w d y) j).testBit d (fun k hk => (reads.1 j hj k hk).2),
      formula_reads_nat, Nat.mod_eq_of_lt b]
  have pin (j k : Nat) (hj : j < m) (hk : k < d+2) (s : Bool) :
      a.bitValue f m d j k s = (valueAt (decode (w+1) (d+2) want) (if s then m+j else j)).testBit k := by
    rw [← complete_query (Nat.two_pow_pos w) f hj hk s]
    exact completed_bits w d fits x y t q j k hj hk s
  have actual (i k : Nat) (hi : i < 2*m) (hk : k < d+2) :
      f (a.query i k) = (valueAt (decode (w+1) (d+2) q) i).testBit k := reads.2.2 i hi k hk
  change (∀ j < m,
    (∀ k < d+2, f (a.query j k) = a.bitValue f m d j k false) ∧
    (∀ k < d+2, f (a.query (m+j) k) = a.bitValue f m d j k true) ∧
    (0 < j → Formula.word (f ∘ a.candidate (j-1)) d < Formula.word (f ∘ a.candidate j) d))
      ↔ q=want ∧ (decode w d y).Pairwise (· < ·)
  constructor
  · intro ok
    constructor
    · apply native_ext (w+1) (d+2)
      intro i hi k hk
      have hi' : i < 2*m := by simpa [m, Nat.pow_succ, Nat.mul_comm] using hi
      rw [← actual i k hi' hk]
      by_cases left : i < m
      · exact ((ok i left).1 k hk).trans (pin i k left hk false)
      · have jlt : i-m < m := by omega
        have e : m+(i-m) = i := by omega
        simpa only [ite_true, e] using ((ok (i-m) jlt).2.1 k hk).trans (pin (i-m) k jlt hk true)
    · apply (adjacent_order _).mp
      intro j hj hp
      rw [decode_length] at hj
      simpa only [candidate j hj, candidate (j-1) (by dsimp [m]; omega)] using (ok j hj).2.2 hp
  · rintro ⟨eq,ordered⟩ j hj
    constructor
    · intro k hk
      rw [actual j k (by omega) hk, pin j k hj hk false, eq]; rfl
    constructor
    · intro k hk
      rw [actual (m+j) k (by omega) hk, pin j k hj hk true, eq]; rfl
    · intro hp
      rw [candidate j hj, candidate (j-1) (by omega)]
      exact (adjacent_order _).mpr ordered j (by rwa [decode_length]) hp

private theorem sum_unique {α : Type} [DecidableEq α] (ls : List α) (a : α) (value : α → Int) (nd : ls.Nodup) :
    (ls.map (fun x => if x = a then value x else 0)).sum = if a ∈ ls then value a else 0 := by
  classical
  induction ls with
  | nil => simp
  | cons b l ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    by_cases e : b=a
    · subst b; simp [ih tail,fresh]
    · simp [e, Ne.symm e, ih tail]

open scoped Classical in
/-- Sum over all possible grouped query assignments to the existing checker. -/
theorem sum_native_query (w d : Nat) (fits : 2^w ≤ 2^d) (x y : Val (tree w (word d)))
    (t : Val (word (decode w d y).length)) (v : Val (tree (w+1) (word (d+2))) → Int) :
    ((assignments (tree (w+1) (word (d+2)))).map (fun q =>
      if (flat (2^w) d (Nat.two_pow_pos w)).Consistent (2^w) d (pinArray w d x y t q)
      then v q else 0)).sum =
    if (decode w d y).Pairwise (· < ·) then v (query w d x y t) else 0 := by
  classical
  simp only [consistent_native w d fits]
  by_cases o : (decode w d y).Pairwise (· < ·)
  · simp only [o,and_true,ite_true]
    exact (sum_unique _ (query w d x y t) v (assignments_unique _)).trans (by simp only [all_assignments (tree (w+1) (word (d+2))) (query w d x y t), ite_true])
  · simp only [o,and_false,ite_false]
    have z (l : List (Val (tree (w+1) (word (d+2))))) : (l.map (fun _ => (0:Int))).sum = 0 := by
      induction l <;> simp_all
    exact z _

end CollisionCandidate

namespace CollisionCandidate

/-- Put a mask of the fixed interface width on a candidate of proved matching length. -/
def maskFor (w d : Nat) (y : Val (tree w (word d))) (t : Val (word (2^w))) :
    Val (word (decode w d y).length) := (decode_length w d y).symm ▸ t

def sign : (m : Nat) → Val (word m) → Int
  | 0, _ => 1
  | m+1, t => if t.1 then -sign m t.2 else sign m t.2

private theorem sum_add_lists (xs ys : List Int) : (xs++ys).sum = xs.sum+ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Int.add_assoc]

private theorem sum_neg_list (xs : List α) (f : α → Int) :
    (xs.map (fun x => -f x)).sum = -(xs.map f).sum := by
  induction xs <;> simp_all <;> omega

theorem signed_as_native_sum : ∀ m (f : Val (word m) → Int),
    ((assignments (word m)).map (fun t => sign m t * f t)).sum = signed m f
  | 0, f => by simp [word, assignments, sign, signed]
  | m+1, f => by
    simp only [word, assignments, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_append, List.map_map, Function.comp_def, sign, Bool.false_eq_true, ite_false,
      ite_true, Int.neg_mul, sum_add_lists, sum_neg_list, signed_as_native_sum, signed, Int.sub_eq_add_neg]

private theorem move_mask {n m : Nat} (h : n=m) (f : Val (word n) → Int) :
    signed m (fun t => f (h.symm ▸ t)) = signed n f := by subst m; rfl

private theorem signed_zero (n : Nat) : signed n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [signed,ih]

private theorem native_nodup (w d : Nat) (x : Val (tree w (word d))) :
    (decode w d x).Nodup ↔ (flatten w x).Nodup := by
  change (List.map (readWord d) (flatten w x)).Pairwise (· ≠ ·) ↔ _
  rw [List.pairwise_map]
  constructor
  · intro h
    exact h.imp (fun ne eq => ne (congrArg (readWord d) eq))
  · intro h
    exact h.imp (fun ne eq => ne (by simpa only [write_read] using congrArg (writeWord d) eq))

open scoped Classical in
/-- Exact semantics of the physical pin checker before reducing the integer sum modulo a prime.
Input, candidate, selector and guessed query all have their fixed native wire types. -/
theorem grouped_checker_contraction (w d : Nat) (fits : 2^w ≤ 2^d) (x : Val (tree w (word d))) :
    ((assignments (tree w (word d))).map (fun y =>
      ((assignments (word (2^w))).map (fun u =>
        sign (2^w) u *
        ((assignments (tree (w+1) (word (d+2)))).map (fun q =>
          if (flat (2^w) d (Nat.two_pow_pos w)).Consistent (2^w) d (pinArray w d x y (maskFor w d y u) q)
          then oracle (w+1) (d+2) q else 0)).sum)).sum)).sum =
    if (flatten w x).Nodup then (2:Int)^(2^w-1) else 0 := by
  classical
  have per (y : Val (tree w (word d))) :
      ((assignments (word (2^w))).map (fun u =>
        sign (2^w) u *
        ((assignments (tree (w+1) (word (d+2)))).map (fun q =>
          if (flat (2^w) d (Nat.two_pow_pos w)).Consistent (2^w) d (pinArray w d x y (maskFor w d y u) q)
          then oracle (w+1) (d+2) q else 0)).sum)).sum =
      if (decode w d y).Pairwise (· < ·) then
        signed (decode w d y).length (fun t => oracle (w+1) (d+2) (query w d x y t)) else 0 := by
    simp only [sum_native_query w d fits]
    by_cases o : (decode w d y).Pairwise (· < ·)
    · simp only [o,ite_true]
      rw [signed_as_native_sum]
      exact move_mask (decode_length w d y) (fun t => oracle (w+1) (d+2) (query w d x y t))
    · simp only [o,ite_false]
      exact (signed_as_native_sum _ (fun _ => 0)).trans (signed_zero _)
  simp only [per, ← native_nodup w d x]
  exact grouped_oracle_contraction w d fits x

end CollisionCandidate
#print axioms CollisionCandidate.grouped_checker_contraction
