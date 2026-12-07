import CircuitLowerBound

/-! Size-accounted Boolean formulas for the collision-parity circuit interface.
Each formula compiles into the published straight-line circuit type. -/
namespace CollisionWiring

open CircuitLowerBound

inductive Formula (n : Nat) where
  | pin (i : Fin n)
  | gate (op : Bool → Bool → Bool) (left right : Formula n)

namespace Formula

variable {n : Nat}

def eval (x : Fin n → Bool) : Formula n → Bool
  | .pin i => x i
  | .gate op l r => op (l.eval x) (r.eval x)

def nodes : Formula n → Nat
  | .pin _ => 1
  | .gate _ l r => l.nodes + r.nodes + 1

theorem nodes_pos (e : Formula n) : 0 < e.nodes := by cases e <;> simp [nodes]

structure Row where
  op : Bool → Bool → Bool
  left : Nat
  right : Nat

/-- Rows are in postorder. Inputs can be duplicated, so no sharing bound is assumed. -/
def row : Formula n → Nat → Nat → Row
  | .pin i, _, _ => ⟨fun a _ => a, i, i⟩
  | .gate op l r, start, k =>
    if k < l.nodes then l.row start k
    else if k < l.nodes + r.nodes then r.row (start + l.nodes) (k - l.nodes)
    else ⟨op, start + l.nodes - 1, start + l.nodes + r.nodes - 1⟩

theorem earlier (e : Formula n) (s k : Nat) (hs : n ≤ s) (hk : k < e.nodes) :
    (e.row s k).left < s+k ∧ (e.row s k).right < s+k := by
  induction e generalizing s k with
  | pin i => have := i.isLt; simp only [row]; omega
  | gate op l r il ir =>
    simp only [nodes] at hk
    simp only [row]
    split
    · apply il <;> omega
    · split
      · rename_i h
        have a := ir (s+l.nodes) (k-l.nodes) (by omega) (by omega)
        have t : s + l.nodes + (k-l.nodes) = s+k := by omega
        rwa [t] at a
      · have := l.nodes_pos; have := r.nodes_pos; simp; omega

def compile (e : Formula n) : Circuit n where
  size := e.nodes
  op k := (e.row n k).op
  src₁ k := ⟨_, (e.earlier n k (Nat.le_refl _) k.isLt).1⟩
  src₂ k := ⟨_, (e.earlier n k (Nat.le_refl _) k.isLt).2⟩
  out := ⟨n+e.nodes-1, by have := e.nodes_pos; omega⟩

private theorem run (e : Formula n) (x : Fin n → Bool) (v : Nat → Bool)
    (inputs : ∀ i : Fin n, v i = x i) (s : Nat)
    (steps : ∀ k < e.nodes, v (s+k) =
        (e.row s k).op (v (e.row s k).left) (v (e.row s k).right)) :
    v (s+e.nodes-1) = e.eval x := by
  induction e generalizing s with
  | pin i => simpa [nodes, row, eval, inputs] using steps 0 (by simp [nodes])
  | gate op l r il ir =>
    have left := il s (by
      intro k hk
      simpa [row, hk] using steps k (by simp [nodes]; omega))
    have right := ir (s+l.nodes) (by
      intro k hk
      have h1 : ¬ l.nodes+k < l.nodes := by omega
      have h2 : l.nodes+k < l.nodes+r.nodes := by omega
      simpa [row, h1, h2, Nat.add_assoc] using
        steps (l.nodes+k) (by simp [nodes]; omega))
    have root := steps (l.nodes+r.nodes) (by simp [nodes])
    have h : ¬ l.nodes+r.nodes < l.nodes := by omega
    have t : s+(l.nodes+r.nodes+1)-1 = s+(l.nodes+r.nodes) := by omega
    rw [nodes, t, eval, ← left, ← right]
    simpa only [row, ite_eq_right h, Nat.lt_irrefl, ite_false,
      Nat.add_assoc] using root

theorem compile_eval (e : Formula n) (x : Fin n → Bool) :
    e.compile.eval x = e.eval x := by
  refine run e x (e.compile.val x) ?_ n ?_
  · intro i
    rw [Circuit.val]
    simp [i.isLt]
  · intro k hk
    rw [Circuit.val]
    have h : ¬ n+k < n := by omega
    simp [h, compile, hk]


/-- A constant gate may read any existing pin. -/
def const (p : Fin n) (b : Bool) : Formula n := .gate (fun _ _ => b) (.pin p) (.pin p)

def both (a b : Formula n) := Formula.gate (· && ·) a b

def all (p : Fin n) (f : Nat → Formula n) : Nat → Formula n
  | 0 => const p true
  | k+1 => both (all p f k) (f k)

theorem all_spec (x : Fin n → Bool) (p : Fin n) (f : Nat → Formula n) (k : Nat) :
    (all p f k).eval x = true ↔ ∀ i < k, (f i).eval x = true := by
  induction k with
  | zero => simp [all, const, eval]
  | succ k ih =>
    simp only [all, both, eval, Bool.and_eq_true, ih]
    constructor
    · intro ⟨h, last⟩ i hi
      by_cases e : i = k
      · simpa [e] using last
      · exact h i (by omega)
    · intro h
      exact ⟨fun i hi => h i (by omega), h k (by omega)⟩

theorem all_size (p : Fin n) (f : Nat → Formula n) (k c : Nat)
    (h : ∀ i < k, (f i).nodes ≤ c) : (all p f k).nodes ≤ 3 + k*(c+1) := by
  induction k with
  | zero => simp [all, const, nodes]
  | succ k ih =>
    have smaller := ih (fun i hi => h i (by omega))
    have last := h k (by omega)
    simp only [all, both, nodes, Nat.succ_mul]
    omega

/-- Interpret least-significant-bit-first words as natural numbers. -/
def word (bits : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => word bits k + (if bits k then 2^k else 0)

theorem word_lt (bits : Nat → Bool) (k : Nat) : word bits k < 2^k := by
  induction k with
  | zero => simp [word]
  | succ k ih => cases h : bits k <;> simp [word, h, Nat.pow_succ] <;> omega

def lessWord (p : Fin n) (a b : Nat → Fin n) : Nat → Formula n
  | 0 => const p false
  | k+1 =>
    let u := Formula.pin (a k)
    let v := Formula.pin (b k)
    .gate (· || ·) (.gate (fun l r => !l && r) u v)
      (both (.gate (· == ·) u v) (lessWord p a b k))

theorem lessWord_spec (p : Fin n) (a b : Nat → Fin n) (d : Nat) (x : Fin n → Bool) :
    (lessWord p a b d).eval x = decide (word (x ∘ a) d < word (x ∘ b) d) := by
  induction d with
  | zero => simp [lessWord, const, eval, word]
  | succ k ih =>
    have ha := word_lt (x ∘ a) k
    have hb := word_lt (x ∘ b) k
    cases ea : x (a k) <;> cases eb : x (b k) <;>
      simp [lessWord, both, eval, ih, word, Function.comp_apply, ea, eb] <;> omega

theorem lessWord_size (p : Fin n) (a b : Nat → Fin n) (d : Nat) :
    (lessWord p a b d).nodes = 3 + 8*d := by
  induction d with
  | zero => rfl
  | succ k ih => simp [lessWord, both, nodes, ih]; omega

end Formula

/-! A layout names the data and query pins, permitting the same relation to be
plugged into different circuit boundaries. Each obligation below is semantic. -/
structure Layout (n : Nat) where
  anchor : Fin n
  original : Nat → Nat → Fin n
  candidate : Nat → Nat → Fin n
  select : Nat → Fin n
  query : Nat → Nat → Fin n

namespace Layout
open Formula
variable {n : Nat} (a : Layout n)

private def expected (m d j k : Nat) (second : Bool) : Formula n :=
  if k < d then
    if second then .gate (fun s y => if s then y else (m-1-j).testBit k)
        (.pin (a.select j)) (.pin (a.candidate j k))
    else .pin (a.original j k)
  else if second && decide (k = d) then
    .gate (fun s _ => !s) (.pin (a.select j)) (.pin (a.select j))
  else const a.anchor false

/-- The two query words carry an original and either a candidate or a tagged reserve. -/
def bitValue (x : Fin n → Bool) (m d j k : Nat) (second : Bool) : Bool :=
  if k < d then
    if second then (if x (a.select j) then x (a.candidate j k) else (m-1-j).testBit k)
    else x (a.original j k)
  else second && decide (k = d) && !x (a.select j)

private theorem expected_eval (x : Fin n → Bool) (m d j k : Nat) (b : Bool) :
    (a.expected m d j k b).eval x = a.bitValue x m d j k b := by
  cases b <;> by_cases h : k < d <;> by_cases t : k = d <;>
    simp [expected, bitValue, h, t, eval, const] <;> rfl

private theorem expected_size (m d j k : Nat) (b : Bool) :
    (a.expected m d j k b).nodes ≤ 3 := by
  cases b <;> by_cases h : k < d <;> by_cases t : k = d <;>
    simp [expected, h, t, const, nodes]

private def pins (m d j : Nat) (b : Bool) : Formula n :=
  all a.anchor (fun k => .gate (· == ·)
      (.pin (a.query (if b then m+j else j) k)) (a.expected m d j k b)) (d+2)

private def increasing (d j : Nat) : Formula n :=
  if j = 0 then const a.anchor true
  else lessWord a.anchor (a.candidate (j-1)) (a.candidate j) d

def relation (m d : Nat) : Formula n :=
  all a.anchor (fun j => both (both (a.pins m d j false) (a.pins m d j true))
                                  (a.increasing d j)) m

def Consistent (m d : Nat) (x : Fin n → Bool) : Prop :=
  ∀ j < m,
    (∀ k < d+2, x (a.query j k) = a.bitValue x m d j k false) ∧
    (∀ k < d+2, x (a.query (m+j) k) = a.bitValue x m d j k true) ∧
    (0 < j → word (x ∘ a.candidate (j-1)) d < word (x ∘ a.candidate j) d)

private theorem pins_spec (x : Fin n → Bool) (m d j : Nat) (b : Bool) :
    (a.pins m d j b).eval x = true ↔
    ∀ k < d+2, x (a.query (if b then m+j else j) k) = a.bitValue x m d j k b := by
  simp [pins, all_spec, eval, expected_eval]

theorem circuit_correct (m d : Nat) (x : Fin n → Bool) :
    (a.relation m d).compile.eval x = true ↔ a.Consistent m d x := by
  simp only [compile_eval, relation, all_spec, both, eval, Bool.and_eq_true,
    pins_spec, Consistent, ite_true]
  apply forall_congr'; intro j
  apply forall_congr'; intro _
  by_cases h : j = 0
  · simp [increasing, h, const, eval]
  · have hj : 0 < j := by omega
    simp [increasing, h, hj, lessWord_spec, and_assoc]

private theorem pins_size (m d j : Nat) (b : Bool) : (a.pins m d j b).nodes ≤ 3+(d+2)*6 := by
  apply all_size _ _ _ 5
  intro k _
  have := a.expected_size m d j k b
  simp only [nodes]; omega

theorem circuit_size (m d : Nat) :
    (a.relation m d).compile.size ≤ 3 + m*(20*d+36) := by
  change (a.relation m d).nodes ≤ _
  unfold relation
  have bound := all_size a.anchor
    (fun j => both (both (a.pins m d j false) (a.pins m d j true)) (a.increasing d j))
    m (20*d+35) (by
      intro j _
      have h1 := a.pins_size m d j false
      have h2 := a.pins_size m d j true
      have h3 : (a.increasing d j).nodes ≤ 3 + 8*d := by
        by_cases h : j = 0 <;> simp [increasing, h, const, nodes, lessWord_size]
      simp only [both, nodes]; omega)
  exact bound

/-- Flat order shared by the executable generator: original, candidate, selectors, query. -/
def width (m d : Nat) := 2*(m*d)+m+2*m*(d+2)

private def addr (m d : Nat) (hm : 0 < m) (i : Nat) : Fin (width m d) :=
  ⟨i % width m d, Nat.mod_lt _ (by unfold width; omega)⟩

def flat (m d : Nat) (hm : 0 < m) : Layout (width m d) where
  anchor := addr m d hm 0
  original j k := addr m d hm (j*d+k)
  candidate j k := addr m d hm (m*d+j*d+k)
  select j := addr m d hm (2*(m*d)+j)
  query q k := addr m d hm (2*(m*d)+m+q*(d+2)+k)

private theorem index_lt {j m k d : Nat} (hj : j < m) (hk : k < d) : j*d+k < m*d := by
  have h := Nat.mul_le_mul_right d (show j+1 ≤ m by omega)
  rw [Nat.succ_mul] at h
  omega

/-- No legal pin wraps around the physical input array. -/
theorem flat_addresses {m d : Nat} (hm : 0 < m) :
    (∀ j < m, ∀ k < d, ((flat m d hm).original j k).val = j*d+k ∧
      ((flat m d hm).candidate j k).val = m*d+j*d+k) ∧
    (∀ j < m, ((flat m d hm).select j).val = 2*(m*d)+j) ∧
    (∀ q < 2*m, ∀ k < d+2, ((flat m d hm).query q k).val = 2*(m*d)+m+q*(d+2)+k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj k hk
    have h := index_lt hj hk
    constructor <;> apply Nat.mod_eq_of_lt <;> unfold width <;> omega
  · intro j hj
    apply Nat.mod_eq_of_lt; unfold width; omega
  · intro q hq k hk
    have h := index_lt hq hk
    apply Nat.mod_eq_of_lt; unfold width; omega

theorem linear_size (m d : Nat) (hd : 2 ≤ d) :
    (a.relation m d).compile.size ≤ 3+38*(m*d) := by
  have k : 20*d+36 ≤ 38*d := by omega
  have h := Nat.mul_le_mul_left m k
  have e : m*(38*d) = 38*(m*d) := Nat.mul_left_comm _ _ _
  rw [e] at h
  have := a.circuit_size m d
  omega

end Layout
end CollisionWiring

#print axioms CollisionWiring.Formula.compile_eval
#print axioms CollisionWiring.Layout.circuit_correct
#print axioms CollisionWiring.Layout.flat_addresses
#print axioms CollisionWiring.Layout.linear_size
