import MarginalKernel

namespace CollisionCandidate.SharedBoundary

/-- Signed interaction of a downstream use of the shared bits. -/
def interaction {F : Type} [Field F] (n : Nat) (T : (Fin n → Bool) → F) :=
  ∑ x, if parity n x then -T x else T x

/-- Composition formula. Among two modular transcript tables with all proper marginals
equal, a downstream circuit sees exactly the product of two field elements: the
upstream discrepancy at zero and the downstream full interaction. -/
theorem composed_discrepancy {F : Type} [Field F] (n : Nat) (L R T : (Fin n → Bool) → F)
    (h : ∀ i x,L x+L (toggle i x)=R x+R (toggle i x)) :
    (∑ x,L x*T x)-(∑ x,R x*T x) =
      (L (fun _=>false)-R (fun _=>false))*interaction n T := by
  rw [← Finset.sum_sub_distrib]
  unfold interaction
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  rw [← sub_mul,(marginal_kernel n L R).mp h x]
  cases parity n x <;> simp <;> ring

/-- An observer that ignores any single coordinate cannot see the discrepancy. -/
theorem insensitive_interaction {F : Type} [Field F] (n : Nat) (i : Fin n)
    (T : (Fin n → Bool) → F) (h : ∀ x,T (toggle i x)=T x) : interaction n T=0 := by
  have per (x : Fin n → Bool) :
      (if parity n x then -T x else T x) =
      (if !(parity n x) then T x else 0)-(if parity n x then T x else 0) := by
    cases parity n x <;> simp
  unfold interaction
  simp_rw [per]
  rw [Finset.sum_sub_distrib,proper_marginals n i T h,sub_self]

/-- Even a circuit testing one fully specified word achieves unit interaction at
every width. Together with fold_circuit this gives an explicit linear-size consumer. -/
theorem zero_interaction (F : Type) [Field F] (n : Nat) :
    interaction n (fun x=>if allZero n x then (1:F) else 0)=1 := by
  unfold interaction
  have per (x : Fin n → Bool) : (if parity n x then -(if allZero n x then (1:F) else 0)
      else (if allZero n x then 1 else 0))=(if x=(fun _=>false) then 1 else 0) := by
    by_cases h : x=(fun _=>false)
    · subst x; simp [parity_zero,allZero_iff]
    · have hz : allZero n x=false := Bool.eq_false_iff.mpr (fun c=>h ((allZero_iff n x).mp c))
      simp [hz,h]
  simp only [per,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end CollisionCandidate.SharedBoundary
#print axioms CollisionCandidate.SharedBoundary.composed_discrepancy
#print axioms CollisionCandidate.SharedBoundary.insensitive_interaction
#print axioms CollisionCandidate.SharedBoundary.zero_interaction
