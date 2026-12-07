import Shadow

namespace CollisionCandidate.SharedBoundary

/-- The Boolean cube is connected by one-coordinate flips. -/
theorem constant_of_toggles {A : Type} (n : Nat) (f : (Fin n → Bool) → A)
    (inv : ∀ i x,f (toggle i x)=f x) (x : Fin n → Bool) :
    f x=f (fun _=>false) := by
  induction n with
  | zero => exact congrArg f (funext fun i=>i.elim0)
  | succ n ih =>
    let add (tail : Fin n → Bool) : Fin (n+1) → Bool := Fin.cases false tail
    let rest := fun i : Fin n=>x i.succ
    have h₀ : f x=f (add rest) := by
      cases e : x 0 with
      | false =>
        apply congrArg f
        funext i; exact Fin.cases e (fun _=>rfl) i
      | true =>
        rw [← inv 0 x]
        apply congrArg f; funext i; refine Fin.cases ?_ (fun j => ?_) i
        · simp [toggle,add,e]
        · simp [toggle,add,rest]
    have t (i : Fin n) (y : Fin n → Bool) :
        add (toggle i y) = toggle i.succ (add y) := by
      have ne : (0 : Fin (n+1))≠i.succ := by intro e; have eq := congrArg Fin.val e; change 0=i.val+1 at eq; omega
      funext j; refine Fin.cases ?_ (fun k=>?_) j <;> simp [add,toggle,ne]
    have low := ih (fun y => f (add y)) (fun i y=> by rw [t,inv]) rest
    rw [h₀,low]
    apply congrArg f; funext i; exact Fin.cases rfl (fun _=>rfl) i

/-- A complete characterization over any field, including characteristic two. Matching
every (n−1)-coordinate marginal leaves a single alternating additive discrepancy. -/
theorem marginal_kernel {F : Type} [Field F] (n : Nat) (L R : (Fin n → Bool) → F) :
    (∀ i x, L x+L (toggle i x)=R x+R (toggle i x)) ↔
    (∀ x,L x-R x=if parity n x then -(L (fun _=>false)-R (fun _=>false))
      else L (fun _=>false)-R (fun _=>false)) := by
  let D := fun x=>L x-R x
  let orient := fun x=>if parity n x then -D x else D x
  constructor
  · intro h
    have neg (i : Fin n) (x : Fin n → Bool) : D (toggle i x)= -D x := by
      dsimp [D]; linear_combination h i x
    have inv (i : Fin n) (x : Fin n → Bool) : orient (toggle i x)=orient x := by
      simp only [orient,parity_toggle,neg]; cases parity n x <;> simp
    intro x
    have eq := constant_of_toggles n orient inv x
    simp only [orient,parity_zero,Bool.false_eq_true,ite_false] at eq
    change D x = if parity n x then -D (fun _=>false) else D (fun _=>false)
    cases hx : parity n x <;> simp_all <;> exact neg_eq_iff_eq_neg.mp eq
  · intro h i x
    have a := h x
    have b := h (toggle i x)
    rw [parity_toggle] at b
    cases hx : parity n x <;> simp [hx] at a b <;> linear_combination a+b

/-- The value at one fully pinned transcript resolves the only ambiguity. -/
theorem recover_from_marginals {F : Type} [Field F] (n : Nat) (L R : (Fin n → Bool) → F)
    (h : ∀ i x,L x+L (toggle i x)=R x+R (toggle i x))
    (origin : L (fun _=>false)=R (fun _=>false)) : L=R := by
  funext x
  have z := (marginal_kernel n L R).mp h x
  apply sub_eq_zero.mp
  simpa [origin] using z

end CollisionCandidate.SharedBoundary
#print axioms CollisionCandidate.SharedBoundary.marginal_kernel
#print axioms CollisionCandidate.SharedBoundary.recover_from_marginals
