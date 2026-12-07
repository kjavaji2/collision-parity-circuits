import Candidates
import SelectedWords

open OAI.LinearAlgebra.MatrixExponent Accounting CollisionWiring
open scoped Accounting

namespace CollisionCandidate

def assignments : (a : Wire) → List (Val a)
  | .unit => [()]
  | .bit => [false,true]
  | .pair a b => (assignments a).flatMap (fun x => (assignments b).map (fun y => (x,y)))

theorem all_assignments : ∀ a (x : Val a), x ∈ assignments a
  | .unit, () => by simp [assignments]
  | .bit, x => by cases x <;> simp [assignments]
  | .pair a b, (x,y) => by simp [assignments, all_assignments a x, all_assignments b y]

theorem assignments_unique : ∀ a, (assignments a).Nodup
  | .bit => by decide
  | .unit => by decide
  | .pair a b => by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro x _
      apply List.pairwise_map.mpr
      exact (assignments_unique b).imp (fun ne e => ne (Prod.mk.inj e).2)
    · apply (assignments_unique a).imp
      intro x z ne u hu v hv eq
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
      exact ne (Prod.mk.inj eq).1

theorem word_pin : ∀ d n (i : Fin d), CircuitLowerBound.wget d (writeWord d n) i = n.testBit i.val
  | 0, _, i => i.elim0
  | d+1, n, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simpa [CircuitLowerBound.wget, writeWord, Nat.testBit_succ] using word_pin d (n/2) j

theorem formula_reads_nat (d n : Nat) : Formula.word n.testBit d = n % 2^d := by
  induction d with
  | zero => simp [Formula.word, Nat.mod_one]
  | succ d ih =>
    have bit : n.testBit d = decide (n / 2^d % 2 = 1) := by
      simpa only [Nat.zero_add, Nat.testBit_zero] using (Nat.testBit_div_two_pow (n := d) n 0).symm
    rw [Formula.word, ih, Nat.mod_pow_succ, bit]
    rcases (show n / 2^d % 2 = 0 ∨ n / 2^d % 2 = 1 by omega) with e | e <;> simp [e]

/-- The extra payload bit distinguishes reserve from real words. The highest bit is zero. -/
def code (d : Nat) : TaggedWord → Nat
  | .inl n => n
  | .inr n => 2^d+n

def Fits (d : Nat) : TaggedWord → Prop
  | .inl n | .inr n => n < 2^d

private theorem code_inj {d : Nat} {a b : TaggedWord} (ha : Fits d a) (hb : Fits d b) :
    code d a = code d b ↔ a = b := by
  cases a <;> cases b <;> simp_all [code, Fits] <;> omega

theorem tagged_pairs {d : Nat} (xs : List TaggedWord) (fits : ∀ a ∈ xs, Fits d a) :
    collisionPairs (xs.map (code d)) = collisionPairs xs := by
  have counts (a : TaggedWord) (ha : Fits d a) (l : List TaggedWord) (hl : ∀ b ∈ l, Fits d b) :
      (l.map (code d)).count (code d a) = l.count a := by
    induction l with
    | nil => rfl
    | cons b l ih =>
      have hb := hl b (by simp)
      have t := ih (fun k hk => hl k (by simp [hk]))
      by_cases e : b = a
      · subst b; simp [t]
      · have en := fun h => e ((code_inj hb ha).mp h)
        simp [List.count_cons_of_ne e, List.count_cons_of_ne en, t]
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := fits a (by simp)
    have ht : ∀ b ∈ xs, Fits d b := fun b hb => fits b (by simp [hb])
    simp only [List.map_cons, collisionPairs, counts a ha xs ht, ih ht]

private theorem chosen_size (ys : List Nat) (t : Val (word ys.length)) :
    (chosenWords ys t).length = ys.length := by
  induction ys with
  | nil => rfl
  | cons y l ih => simp [chosenWords, ih]

private theorem chosen_fits (d : Nat) (ys : List Nat) (t : Val (word ys.length))
    (h : ys.length ≤ 2^d) (bound : ∀ a ∈ ys, a < 2^d) :
    ∀ u ∈ chosenWords ys t, Fits d u := by
  induction ys with
  | nil => simp [chosenWords]
  | cons y ys ih =>
    have hy := bound y (by simp)
    have tail := ih t.2 (by simp at h; omega) (fun a ha => bound a (by simp [ha]))
    cases b : t.1 <;>
      simp_all [chosenWords, Fits, realWord, reserveWord] <;> omega

private theorem wide_code (d : Nat) (u : TaggedWord) (hu : Fits d u) : code d u < 2^(d+2) := by
  cases u <;> simp_all [Fits, code, Nat.pow_succ] <;> omega

/-- The actual two halves of the grouped query. Each half has 2^w words. -/
noncomputable def query (w d : Nat) (x y : Val (tree w (word d)))
    (t : Val (word (decode w d y).length)) : Val (tree (w+1) (word (d+2))) :=
  (encode w (d+2) (decode w d x),
   encode w (d+2) ((chosenWords (decode w d y) t).map (code d)))

theorem decode_query (w d : Nat) (h : 2^w ≤ 2^d) (x y : Val (tree w (word d)))
    (t : Val (word (decode w d y).length)) :
    decode (w+1) (d+2) (query w d x y t) =
      ((decode w d x).map realWord ++ chosenWords (decode w d y) t).map (code d) := by
  have hy := chosen_fits d _ t (by rwa [decode_length]) (decode_bound w d y)
  have hx : ∀ n ∈ decode w d x, n < 2^(d+2) := by
    intro n hn
    exact wide_code d (realWord n) (decode_bound w d x n hn)
  have left := decode_encode w (d+2) _ (decode_length w d x) hx
  have right := decode_encode w (d+2) ((chosenWords (decode w d y) t).map (code d)) (by rw [List.length_map, chosen_size, decode_length])
    (fun n hn => by obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hn; exact wide_code d u (hy u hu))
  change List.map _ (flatten w _ ++ flatten w _) = _
  rw [List.map_append]
  change decode w (d+2) _ ++ decode w (d+2) _ = _
  simp only [query, left, right]
  simp [List.map_map, Function.comp_def, realWord, code]

/-- A single Boolean collision-parity response, evaluated on the actual widened tree. -/
def oracle (w d : Nat) (q : Val (tree w (word d))) : Int :=
  if collisionPairs (decode w d q) % 2 = 0 then 1 else 0

theorem oracle_response (w d : Nat) (h : 2^w ≤ 2^d) (x y : Val (tree w (word d)))
    (t : Val (word (decode w d y).length)) :
    oracle (w+1) (d+2) (query w d x y t) =
    if collisionPairs (selectedWords (decode w d y) ((decode w d x).map realWord) t) % 2 = 0 then 1 else 0 := by
  rw [oracle, decode_query w d h, tagged_pairs, collisionPairs_perm (chosen_perm _ _ t).symm]
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨n,hn,rfl⟩ := List.mem_map.mp ha
    exact decode_bound w d x n hn
  · exact chosen_fits d _ t (by rwa [decode_length]) (decode_bound w d y) a ha

def signed : (m : Nat) → (Val (word m) → Int) → Int
  | 0, f => f ()
  | m+1, f => signed m (fun t => f (false,t)) - signed m (fun t => f (true,t))

private theorem signed_ext : ∀ m (f g : Val (word m) → Int), (∀ t, f t = g t) → signed m f = signed m g :=
  fun m _ _ eq => congrArg (signed m) (funext eq)

theorem signed_selected (ys : List Nat) (zs : List TaggedWord) :
    signed ys.length (fun t => if collisionPairs (selectedWords ys zs t) % 2 = 0 then 1 else 0) =
      signedWordCalls ys zs := by
  induction ys generalizing zs with
  | nil => change (if _ then _ else _) = (if decide _ then _ else _); by_cases h : collisionPairs zs % 2 = 0 <;> simp [selectedWords,h]
  | cons y ys ih =>
    simp only [List.length_cons, signed, selectedWords, Bool.false_eq_true, ite_false,
      ite_true, signedWordCalls, ih]

/-- All finite assignments are supplied constructively. The oracle has a single grouped query
per summand. The signed sum uses the physical selector words in least-index-first order. -/
theorem grouped_oracle_contraction (w d : Nat) (h : 2^w ≤ 2^d) (x : Val (tree w (word d))) :
    ((assignments (tree w (word d))).map (fun y =>
      if (decode w d y).Pairwise (· < ·) then
        signed (decode w d y).length (fun t => oracle (w+1) (d+2) (query w d x y t))
      else 0)).sum = if (decode w d x).Nodup then (2:Int)^(2^w-1) else 0 := by
  have point (y : Val (tree w (word d))) :
      signed (decode w d y).length (fun t => oracle (w+1) (d+2) (query w d x y t)) =
        signedWordCalls (decode w d y) ((decode w d x).map realWord) :=
    (signed_ext _ _ _ (oracle_response w d h x y)).trans (signed_selected _ _)
  simp only [point]
  exact grouped_contraction w d x _ (assignments_unique _) (all_assignments _)

end CollisionCandidate
#print axioms CollisionCandidate.grouped_oracle_contraction
