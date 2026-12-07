import CollisionWiring

namespace CollisionWiring.Layout
open Formula

def queryBase (m d : Nat) := 2*(m*d)+m

/-- Fill all physical query bits from the visible data. Existing values in
the query area are ignored. -/
def complete (m d : Nat) (hm : 0 < m) (x : Fin (width m d) → Bool)
    (i : Fin (width m d)) : Bool :=
  if i.val < queryBase m d then x i else
    let q := (i.val-queryBase m d)/(d+2)
    let k := (i.val-queryBase m d)%(d+2)
    if q < m then (flat m d hm).bitValue x m d q k false
    else (flat m d hm).bitValue x m d (q-m) k true

private theorem within {j m k d : Nat} (hj : j < m) (hk : k < d) : j*d+k < m*d := by
  have h := Nat.mul_le_mul_right d (show j+1 ≤ m by omega)
  rw [Nat.succ_mul] at h
  omega

theorem complete_query {m d j k : Nat} (hm : 0 < m) (x : Fin (width m d) → Bool)
    (hj : j < m) (hk : k < d+2) (second : Bool) :
    complete m d hm x ((flat m d hm).query (if second then m+j else j) k) =
    (flat m d hm).bitValue x m d j k second := by
  have step (q : Nat) (hq : q < 2*m) :
      complete m d hm x ((flat m d hm).query q k) =
        if q < m then (flat m d hm).bitValue x m d q k false
        else (flat m d hm).bitValue x m d (q-m) k true := by
    have addr := (flat_addresses hm (d := d)).2.2 q hq k hk
    change ((flat m d hm).query q k).val = queryBase m d + q*(d+2)+k at addr
    have hi : ¬ ((flat m d hm).query q k).val < queryBase m d := by omega
    have off : ((flat m d hm).query q k).val - queryBase m d = q*(d+2)+k := by omega
    have div : (q*(d+2)+k)/(d+2) = q := by
      rw [Nat.mul_comm q, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, Nat.add_zero]
    have rem : (q*(d+2)+k)%(d+2) = k := by simp [Nat.add_mod, Nat.mod_eq_of_lt hk]
    simp only [complete, hi, ite_false, off, div, rem]
  cases second <;> simp [step, hj, show j < 2*m by omega, show m+j < 2*m by omega,
    show ¬ m+j < m by omega]

private theorem visible_payload {m d j k : Nat} (hm : 0 < m) (hj : j < m)
    (x y : Fin (width m d) → Bool) (second : Bool)
    (agree : ∀ i : Fin (width m d), i.val < queryBase m d → x i = y i) :
    (flat m d hm).bitValue x m d j k second =
      (flat m d hm).bitValue y m d j k second := by
  let a := flat m d hm
  have sel : (a.select j).val < queryBase m d := by
    dsimp [a]; rw [(flat_addresses hm).2.1 j hj]; unfold queryBase; omega
  by_cases h : k < d
  · obtain ⟨orig,cand⟩ := (flat_addresses hm).1 j hj k h
    have idx := within hj h
    have o : (a.original j k).val < queryBase m d := by dsimp [a]; rw [orig]; unfold queryBase; omega
    have c : (a.candidate j k).val < queryBase m d := by dsimp [a]; rw [cand]; unfold queryBase; omega
    change a.bitValue _ _ _ _ _ _ = a.bitValue _ _ _ _ _ _
    simp [bitValue, h, agree _ o, agree _ c, agree _ sel]
  · change a.bitValue _ _ _ _ _ _ = a.bitValue _ _ _ _ _ _
    simp [bitValue, h, agree _ sel]

private theorem same_payload {m d j k : Nat} (hm : 0 < m) (hj : j < m)
    (x : Fin (width m d) → Bool) (second : Bool) :
    (flat m d hm).bitValue (complete m d hm x) m d j k second =
      (flat m d hm).bitValue x m d j k second :=
  visible_payload hm hj _ _ second (fun i hi => by simp [complete, hi])

private theorem word_congr (f g : Nat → Bool) (d : Nat) (h : ∀ k < d, f k = g k) :
    word f d = word g d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [word, h d (by omega), ih (fun k hk => h k (by omega))]

def Ordered {n : Nat} (a : Layout n) (m d : Nat) (x : Fin n → Bool) : Prop :=
  ∀ j < m, 0 < j → word (x ∘ a.candidate (j-1)) d < word (x ∘ a.candidate j) d

theorem complete_accepts_iff {m d : Nat} (hm : 0 < m) (x : Fin (width m d) → Bool) :
    (flat m d hm).Consistent m d (complete m d hm x) ↔ (flat m d hm).Ordered m d x := by
  have w (j : Nat) (hj : j < m) :
      word (complete m d hm x ∘ (flat m d hm).candidate j) d =
      word (x ∘ (flat m d hm).candidate j) d := by
    apply word_congr; intro k hk
    have addr := ((flat_addresses hm).1 j hj k hk).2
    have idx := within hj hk
    have lt : ((flat m d hm).candidate j k).val < queryBase m d := by unfold queryBase; omega
    simp [Function.comp_apply, complete, lt]
  constructor
  · intro h j hj hp; simpa [w j hj, w (j-1) (by omega)] using (h j hj).2.2 hp
  · intro h j hj
    refine ⟨?_,?_,fun hp => ?_⟩
    · intro k hk; simpa [same_payload hm hj] using complete_query hm x hj hk false
    · intro k hk; simpa [same_payload hm hj] using complete_query hm x hj hk true
    · simpa [w j hj, w (j-1) (by omega)] using h j hj hp

private theorem address_cases {m d : Nat} (hm : 0 < m) (i : Fin (width m d))
    (hi : ¬ i.val < queryBase m d) :
    ∃ j < m, ∃ k < d+2, ∃ b : Bool, (flat m d hm).query (if b then m+j else j) k = i := by
  let off := i.val-queryBase m d
  let q := off / (d+2)
  let k := off % (d+2)
  have pos : 0 < d+2 := by omega
  have hk : k < d+2 := Nat.mod_lt _ pos
  have size : i.val < queryBase m d + (2*m)*(d+2) := i.isLt
  have hq : q < 2*m := (Nat.div_lt_iff_lt_mul pos).mpr (by dsimp [off]; omega)
  have hsum : (d+2)*q+k = off := Nat.div_add_mod _ _
  rw [Nat.mul_comm] at hsum
  have addr : (flat m d hm).query q k = i := by
    apply Fin.ext
    rw [(flat_addresses hm).2.2 q hq k hk]
    change queryBase m d + q*(d+2)+k = i.val
    dsimp [off] at hsum
    omega
  by_cases first : q < m
  · exact ⟨q, first, k, hk, false, addr⟩
  · refine ⟨q-m, by omega, k, hk, true, ?_⟩
    simpa [show m+(q-m) = q by omega] using addr

/-- Any accepted extension of the visible bits equals the canonical one.
Together with complete_accepts_iff this gives exactly one query assignment
for an ordered candidate and none for an unordered one. -/
theorem unique_extension {m d : Nat} (hm : 0 < m) (x y : Fin (width m d) → Bool)
    (agree : ∀ i : Fin (width m d), i.val < queryBase m d → x i = y i)
    (valid : (flat m d hm).Consistent m d y) : complete m d hm x = y := by
  funext i
  by_cases hi : i.val < queryBase m d
  · simp [complete, hi, agree i hi]
  · obtain ⟨j,hj,k,hk,b,rfl⟩ := address_cases hm i hi
    rw [complete_query hm x hj hk b, visible_payload hm hj x y b agree]
    cases b
    · exact ((valid j hj).1 k hk).symm
    · exact ((valid j hj).2.1 k hk).symm

end CollisionWiring.Layout
#print axioms CollisionWiring.Layout.complete_accepts_iff
#print axioms CollisionWiring.Layout.unique_extension

namespace CollisionWiring.Layout

/-- The reserve payloads name distinct positions whenever d bits can
represent all m indices. Injectivity can fail at other widths. -/
theorem reserve_injective {m d j l : Nat} (fits : m ≤ 2^d) (hj : j < m) (hl : l < m)
    (same : ∀ k < d, (m-1-j).testBit k = (m-1-l).testBit k) : j = l := by
  have h : (m-1-j) % (2^d) = (m-1-l) % (2^d) := by
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < d <;> simp [Nat.testBit_mod_two_pow, hk, same]
  rw [Nat.mod_eq_of_lt (show m-1-j < 2^d by omega),
      Nat.mod_eq_of_lt (show m-1-l < 2^d by omega)] at h
  omega

end CollisionWiring.Layout
#print axioms CollisionWiring.Layout.reserve_injective
