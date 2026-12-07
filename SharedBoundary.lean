import ParitySeparation

open OAI.LinearAlgebra.MatrixExponent CircuitLowerBound CollisionWiring
namespace CollisionCandidate.SharedBoundary

/-- Left-to-right Boolean fold on the very input type used by Circuit.eval. -/
def fold (op : Bool → Bool → Bool) (seed : Bool) :
    (n : Nat) → (Fin n → Bool) → Bool
  | 0,_ => seed
  | n+1,x => op (x 0) (fold op seed n (fun j=>x j.succ))

abbrev parity := fold Bool.xor false
abbrev allZero := fold (fun bit tail=> !bit && tail) true

def formula {m : Nat} (p : Fin m) (op : Bool → Bool → Bool) (seed : Bool) :
    (n : Nat) → (Fin n → Fin m) → Formula m
  | 0,_ => Formula.const p seed
  | n+1,ι => .gate op (.pin (ι 0)) (formula p op seed n (fun j=>ι j.succ))

theorem fold_circuit {m : Nat} (p : Fin m) (op : Bool → Bool → Bool) (seed : Bool)
    (n : Nat) (ι : Fin n → Fin m) :
    (formula p op seed n ι).compile.size=3+2*n ∧
    ∀ x,(formula p op seed n ι).compile.eval x=fold op seed n (x ∘ ι) := by
  have size (k : Nat) (J : Fin k → Fin m) : (formula p op seed k J).nodes=3+2*k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [formula,Formula.nodes,ih]; omega
  refine ⟨size n ι,?_⟩
  intro x
  rw [Formula.compile_eval]
  induction n with
  | zero => rfl
  | succ n ih =>
    change op (x (ι 0)) ((formula p op seed n (fun j=>ι j.succ)).eval x)=_
    rw [ih]; rfl

def toggle {n : Nat} (i : Fin n) (x : Fin n → Bool) (j : Fin n) :=
  if j=i then !(x j) else x j

def toggleEquiv {n : Nat} (i : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun := toggle i
  invFun := toggle i
  left_inv x := by funext j; by_cases h : j=i <;> simp [toggle,h]
  right_inv x := by funext j; by_cases h : j=i <;> simp [toggle,h]

theorem parity_toggle (n : Nat) (i : Fin n) (x : Fin n → Bool) :
    parity n (toggle i x) = !(parity n x) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · have tail : (fun j : Fin n => toggle (0 : Fin (n+1)) x j.succ)=(fun j=>x j.succ) := by
        funext j; simp [toggle]
      change Bool.xor (toggle 0 x 0) (parity n _) = !(Bool.xor (x 0) (parity n _))
      rw [tail]; simp only [toggle,ite_true]
      cases x 0 <;> cases parity n (fun j=>x j.succ) <;> rfl
    · have tail : (fun j : Fin n => toggle k.succ x j.succ)=toggle k (fun j=>x j.succ) := by
        funext j; simp [toggle]
      change Bool.xor (toggle k.succ x 0) (parity n _) = !(Bool.xor (x 0) (parity n _))
      rw [tail,ih]
      have hk : (0 : Fin (n+1)) ≠ k.succ := by intro e; have eq := congrArg Fin.val e; change 0=k.val+1 at eq; omega
      simp only [toggle,hk,ite_false]
      cases x 0 <;> cases parity n (fun j=>x j.succ) <;> rfl

/-- After forgetting even one boundary bit, both parities have identical weighted
counts. This applies to every pinning and every test that ignores that bit. -/
theorem proper_marginals {R : Type} [AddCommMonoid R] (n : Nat) (i : Fin n)
    (observe : (Fin n → Bool) → R) (insensitive : ∀ x,observe (toggle i x)=observe x) :
    (∑ x, if parity n x then observe x else 0) =
      ∑ x, if !(parity n x) then observe x else 0 := by
  classical
  calc
    _ = ∑ x, if parity n (toggle i x) then observe (toggle i x) else 0 :=
      ((toggleEquiv i).sum_comp (fun x => if parity n x then observe x else 0)).symm
    _ = _ := by simp only [parity_toggle,insensitive]

theorem allZero_iff (n : Nat) (x : Fin n → Bool) : allZero n x=true ↔ x=fun _=>false := by
  induction n with
  | zero => exact ⟨fun _=>funext fun i=>i.elim0,fun _=>rfl⟩
  | succ n ih =>
    change (!x 0 && allZero n (fun i=>x i.succ))=true ↔ _
    rw [Bool.and_eq_true,ih]
    constructor
    · rintro ⟨h,t⟩; funext i
      refine Fin.cases ?_ (fun j=>congrFun t j) i
      simpa using h
    · rintro rfl; exact ⟨rfl,rfl⟩

theorem parity_zero (n : Nat) : parity n (fun _=>false)=false := by
  induction n with
  | zero => rfl
  | succ n ih => change (false ^^ parity n (fun _=>false))=false; rw [ih]; rfl

/-- A linear-size continuation sees the missing correlation over every characteristic.
Even and odd are each tested on the same boundary assignment as the continuation. -/
theorem shared_zero_test (R : Type) [Semiring R] (n : Nat) :
    (∑ x : Fin n → Bool, if allZero n x && !(parity n x) then (1:R) else 0)=1 ∧
    (∑ x : Fin n → Bool, if allZero n x && parity n x then (1:R) else 0)=0 := by
  classical
  simp only [Bool.and_eq_true,allZero_iff,ite_and,Finset.sum_ite_eq',Finset.mem_univ,ite_true,parity_zero]
  simp

/-- Once p indistinguishable accepting extensions have the same visible transcript,
every field-valued continuation sees exactly zero. This loss is specific to characteristic p. -/
theorem invisible_multiplicity (p : Nat) (z : ZMod p) :
    (∑ _ : Fin p,z)=0 := by simp

/-- Each visible transcript may have p extra private witness labels. Even a continuation
that reads *every* visible gate has exactly the same composed value as before. -/
theorem parallel_hidden_labels {T : Type} [Fintype T] (p : Nat)
    (original observed : T → ZMod p) :
    (∑ t,(original t + ∑ _ : Fin p, (1:ZMod p))*observed t) =
      ∑ t,original t*observed t := by simp only [invisible_multiplicity,add_zero]

open scoped Classical in
/-- An ordinary Boolean circuit has a unique transcript on a fixed external input.
A downstream computation may inspect any number of its shared gates. -/
theorem deterministic_trace {n : Nat} (C : Circuit n) (x : Fin n → Bool)
    {R : Type} [AddCommMonoid R] (observe : (Fin C.size → Bool) → R) :
    (∑ g,if C.Consistent x g then observe g else 0) = observe (C.gateVal x) := by
  classical
  simp only [C.consistent_iff,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- Individual Boolean coordinates suffice for a point mass, even after reducing in a field. -/
theorem deterministic_singletons {F : Type} [Field F] {n : Nat} (a b : Fin n → Bool)
    (same : ∀ i,(if a i then (1:F) else 0)=(if b i then 1 else 0)) :
    ∀ {T : Type} (observe : (Fin n → Bool) → T),observe a=observe b := by
  have eq : a=b := by
    funext i; have h := same i
    cases ha : a i <;> cases hb : b i <;> simp_all
  intro T obs; rw [eq]

end CollisionCandidate.SharedBoundary
#print axioms CollisionCandidate.SharedBoundary.deterministic_trace
#print axioms CollisionCandidate.SharedBoundary.deterministic_singletons
#print axioms CollisionCandidate.SharedBoundary.proper_marginals
#print axioms CollisionCandidate.SharedBoundary.shared_zero_test
#print axioms CollisionCandidate.SharedBoundary.fold_circuit
#print axioms CollisionCandidate.SharedBoundary.invisible_multiplicity

#print axioms CollisionCandidate.SharedBoundary.parallel_hidden_labels
