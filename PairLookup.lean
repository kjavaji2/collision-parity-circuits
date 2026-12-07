import CircuitSlots

open OAI.LinearAlgebra.MatrixExponent CircuitLowerBound CollisionWiring
namespace CollisionCandidate
namespace PairLookup
open Formula

/-- Read a single column by the guessed binary row address. Each subtree occurs once. -/
def lookup {n : Nat} (address : Nat → Fin n) : (Nat → Fin n) → Nat → Formula n
  | row, 0 => .pin (row 0)
  | row, k+1 => .gate (· || ·)
      (.gate (fun c v => !c && v) (.pin (address k)) (lookup address row k))
      (both (.pin (address k)) (lookup address (fun j => row (j+2^k)) k))

theorem lookup_eval {n : Nat} (address row : Nat → Fin n) (k : Nat) (x : Fin n → Bool) :
    (lookup address row k).eval x = x (row (Formula.word (x ∘ address) k)) := by
  induction k generalizing row with
  | zero => rfl
  | succ k ih =>
    cases h : x (address k) <;> simp [lookup,eval,both,ih,Formula.word, Function.comp_apply,h]

theorem lookup_nodes {n : Nat} (address row : Nat → Fin n) (w : Nat) :
    (lookup address row w).nodes + 5 = 6*2^w := by
  induction w generalizing row with
  | zero => rfl
  | succ w ih =>
    have a := ih row
    have b := ih (fun j => row (j+2^w))
    simp only [lookup,Formula.nodes,both,Nat.pow_succ]
    omega

def zeros {n : Nat} (p : Fin n) (a b : Nat → Fin n) : Nat → Formula n
  | 0 => const p true
  | k+1 => both (zeros p a b k) (.gate (fun l r => !(l || r)) (.pin (a k)) (.pin (b k)))

theorem zeros_eval {n : Nat} (p : Fin n) (a b : Nat → Fin n) (w : Nat) (x : Fin n → Bool) :
    (zeros p a b w).eval x = true ↔ Formula.word (x ∘ a) w = 0 ∧ Formula.word (x ∘ b) w = 0 := by
  induction w with
  | zero => simp [zeros,const,eval,Formula.word]
  | succ k ih =>
    have pos := Nat.two_pow_pos k
    cases ha : x (a k) <;> cases hb : x (b k) <;>
      simp [zeros,both,eval,ih,Formula.word,Function.comp_apply,ha,hb] <;> omega

theorem zeros_nodes {n : Nat} (p : Fin n) (a b : Nat → Fin n) (w : Nat) :
    (zeros p a b w).nodes = 3+4*w := by
  induction w with
  | zero => rfl
  | succ w ih => simp [zeros,both,nodes,ih]; omega

/-- The all-zero pair contributes a single default witness. All other accepted witnesses
are strictly ordered pairs reading the same row value. -/
def verifier {n : Nat} (p : Fin n) (a b : Nat → Fin n) (row : Nat → Nat → Fin n) (w d : Nat) :
    Formula n :=
  .gate (· || ·) (zeros p a b w) (both (lessWord p a b w)
    (all p (fun k => .gate (· == ·) (lookup a (fun j => row j k) w)
      (lookup b (fun j => row j k) w)) d))

theorem verifier_eval {n : Nat} (p : Fin n) (a b : Nat → Fin n) (row : Nat → Nat → Fin n)
    (w d : Nat) (x : Fin n → Bool) :
    ((verifier p a b row w d).compile.eval x = true) ↔
    let i := Formula.word (x ∘ a) w
    let j := Formula.word (x ∘ b) w
    (i=0 ∧ j=0) ∨ (i<j ∧ ∀ k<d, x (row i k) = x (row j k)) := by
  simp [verifier,compile_eval,both,eval,zeros_eval,lessWord_spec,all_spec,lookup_eval]

theorem verifier_size {n : Nat} (p : Fin n) (a b : Nat → Fin n) (row : Nat → Nat → Fin n)
    (w d : Nat) : (verifier p a b row w d).compile.size ≤ 12+12*w+12*(2^w*d) := by
  have h := all_size p (fun k => Formula.gate (· == ·) (lookup a (fun j=>row j k) w)
    (lookup b (fun j=>row j k) w)) d (12*2^w-1) (by
      intro k hk
      have h₁ := lookup_nodes a (fun j=>row j k) w
      have h₂ := lookup_nodes b (fun j=>row j k) w
      simp only [nodes]; omega)
  have pos := Nat.two_pow_pos w
  have e : 12*2^w-1+1 = 12*2^w := by omega
  rw [e] at h
  change (verifier p a b row w d).nodes ≤ _
  simp only [verifier,both,nodes,zeros_nodes,lessWord_size]
  rw [show 12*(2^w*d)=d*(12*2^w) by ac_rfl]
  omega

end PairLookup
end CollisionCandidate
#print axioms CollisionCandidate.PairLookup.verifier_size
