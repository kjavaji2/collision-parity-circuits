import SharedBoundary

namespace CollisionCandidate.SharedBoundary

/-- A nonnegative integer multiplicity over each visible Boolean gate transcript. -/
def shadow (p n : Nat) (x : Fin n → Bool) : Nat :=
  (if allZero n x then 1 else 0) + (if parity n x then p-1 else 1)

/-- Every observer that omits any one shared bit sees exactly the deterministic all-zero
transcript modulo p. This holds simultaneously for every proper coordinate marginal. -/
theorem shadow_proper (p n : Nat) (hp : 1≤p) (i : Fin n)
    (observe : (Fin n → Bool) → ZMod p) (insensitive : ∀ x,observe (toggle i x)=observe x) :
    (∑ x, (shadow p n x : ZMod p)*observe x) = observe (fun _ => false) := by
  classical
  have neg : ((p-1:Nat):ZMod p) = -1 := by rw [Nat.cast_sub hp]; simp
  have per (x : Fin n → Bool) :
      (shadow p n x : ZMod p)*observe x =
        (if x=(fun _=>false) then observe x else 0) +
        ((if !(parity n x) then observe x else 0)-(if parity n x then observe x else 0)) := by
    by_cases z : x=(fun _=>false)
    · subst x; simp [shadow,allZero_iff,parity_zero,two_mul]
    · have hz : allZero n x=false := Bool.eq_false_iff.mpr (fun H => z ((allZero_iff n x).mp H))
      cases h : parity n x <;> simp [shadow,z,h,hz,neg]
  simp_rw [per]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,proper_marginals n i observe insensitive]
  simp

/-- Joining with the all-zero test on the same visible bits reveals a discrepancy of one
over every prime, even though every proper marginal matched the deterministic transcript. -/
theorem shadow_full (p n : Nat) [Fact p.Prime] :
    (∑ x : Fin n → Bool, (shadow p n x : ZMod p) * (if allZero n x then 1 else 0)) ≠ 1 := by
  classical
  simp only [allZero_iff,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp [shadow,allZero_iff,parity_zero]
  intro h
  exact one_ne_zero (by linear_combination h : (1:ZMod p)=0)

/-- In characteristic two a single additional Boolean witness realizes the misleading
transcript counts with a linear-size ordinary fan-in-two verifier. -/
theorem one_bit_shadow (n : Nat) :
    ∃ C : CircuitLowerBound.Circuit (n+1), C.size=5+2*n ∧
      ∀ x : Fin n → Bool,
        (∑ b : Bool, if C.eval (Fin.cases b x) then (1:Nat) else 0)=shadow 2 n x := by
  let p : Fin (n+1) := 0
  let Z := formula p (fun bit tail=> !bit && tail) true n Fin.succ
  let f := CollisionWiring.Formula.gate (· || ·) (.pin p) Z
  refine ⟨f.compile,?_,?_⟩
  · have size : Z.nodes=3+2*n := (fold_circuit p _ true n Fin.succ).1
    change 1+Z.nodes+1=5+2*n
    omega
  · intro x
    have test (b : Bool) : f.compile.eval (Fin.cases b x)= (b || allZero n x) := by
      have z := (fold_circuit p (fun bit tail=> !bit && tail) true n Fin.succ).2 (Fin.cases b x)
      rw [CollisionWiring.Formula.compile_eval] at z ⊢
      change (b || Z.eval (Fin.cases b x))=(b || allZero n x)
      exact congrArg (fun t => b || t) z
    rw [Fintype.sum_bool]
    simp only [test,shadow]
    cases allZero n x <;> cases parity n x <;> decide

end CollisionCandidate.SharedBoundary
#print axioms CollisionCandidate.SharedBoundary.shadow_proper
#print axioms CollisionCandidate.SharedBoundary.shadow_full

#print axioms CollisionCandidate.SharedBoundary.one_bit_shadow
