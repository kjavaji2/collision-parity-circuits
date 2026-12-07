import ParityLower
import Mathlib.FieldTheory.Finite.Basic

open OAI.LinearAlgebra.MatrixExponent CircuitLowerBound Filter
open scoped Classical
namespace CollisionCandidate

/-- Use the same external input for both networks. The two internal witness assignments
are independent. The extra vertices pay for duplicating the external input exactly once. -/
theorem network_product {F : Type} [Field F] {a : Wire} {f g : Val a → F} {v u : Nat}
    (A : Net F a .unit (fun x _ => f x) v) (B : Net F a .unit (fun x _ => g x) u) :
    ∃ s ≤ wd a+v+u, Net F a .unit (fun x _ => f x*g x) s := by
  obtain ⟨d,hd,D⟩ := DNet.dup F a
  refine ⟨d+(v+u),by omega,?_⟩
  have M := (A.par B).post (Rewire.unit' .unit)
  simpa only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true] using D.comp M

theorem network_power {F : Type} [Field F] {a : Wire} {f : Val a → F} {v : Nat}
    (A : Net F a .unit (fun x _ => f x) v) (k : Nat) :
    ∃ s ≤ (k+1)*v+k*wd a, Net F a .unit (fun x _ => f x^(k+1)) s := by
  induction k with
  | zero => exact ⟨v,by simp,by simpa using A⟩
  | succ k ih =>
    obtain ⟨s,hs,S⟩ := ih
    obtain ⟨u,hu,U⟩ := network_product S A
    refine ⟨u,?_,?_⟩
    · simp only [Nat.succ_mul] at *; omega
    · simpa only [pow_succ (f _) (k+1)] using U

/-- Nonzero acceptance over a fixed finite field can be normalized using q−1 independent copies. -/
theorem nonzero_network {F : Type} [Field F] [Fintype F] {a : Wire} {f : Val a → F} {v : Nat}
    (A : Net F a .unit (fun x _ => f x) v) :
    ∃ s ≤ (Fintype.card F-1)*v + (Fintype.card F-2)*wd a,
      Net F a .unit (fun x _ => if f x=0 then 0 else 1) s := by
  classical
  have card := Fintype.one_lt_card (α:=F)
  obtain ⟨s,hs,S⟩ := network_power A (Fintype.card F-2)
  have E : Fintype.card F-2+1=Fintype.card F-1 := by omega
  rw [E] at hs S
  refine ⟨s,hs,?_⟩
  convert S using 1
  funext x u
  by_cases h : f x=0
  · simp [h,show Fintype.card F-1 ≠ 0 by omega]
  · simp [h,FiniteField.pow_card_sub_one_eq_one _ h]

theorem query_width (w : Nat) : wd (queryWire w (2*w)) = listBits (w+1) := by
  change wd (tree (w+1) (word (2*w+2))) = _
  rw [wd_tree,wd_word]
  unfold listBits
  ring

/-- A representation by trivalent vertices must itself have superlinear size. This covers
Boolean verifiers whose accepting multiplicities first need a field normalization. -/
theorem parity_network_superlinear {F : Type} [Field F] [Fintype F] (two : (2:F)≠0) (c : ℝ) :
    ∀ᶠ w : Nat in atTop, ∀ e,
      Net F (queryWire w (2*w)) .unit (fun q _ => (oracle (w+1) (2*w+2) q:F)) e →
      c * listBits (w+1) < e := by
  obtain ⟨σ,hσ,H⟩ := BatchDescent.manyList F
  have tend : Tendsto (fun w : Nat => (w:ℝ)^σ) atTop atTop :=
    (tendsto_rpow_atTop hσ).comp tendsto_natCast_atTop_atTop
  filter_upwards [H,tend.eventually_ge_atTop (1000+12*max c 0),eventually_ge_atTop 1]
    with w L large hw
  intro e Q
  obtain ⟨v,hv,N⟩ := transfer_size two w (2*w) (by omega)
    (Nat.pow_le_pow_right (by decide) (by omega)) Q
  have R : Realizes F w 1 (v+listBits w) := by
    refine ⟨v,?_,by simp⟩
    simpa only [distinctPower,mul_one] using N.pre (Rewire.unit (dataWire w (2*w)))
  have pos : 1 ≤ listBits w := by
    unfold listBits
    have := Nat.one_le_two_pow (n:=w)
    nlinarith
  have cap : v+listBits w ≤ 300*listBits w+e+30 := by
    simp only [allWires,hiddenWire,queryWire,dataWire,wd,wd_tree,wd_word,Nat.pow_succ] at hv
    unfold listBits
    have p := Nat.mul_le_mul_right (2^w) hw
    ring_nf at hv p ⊢
    omega
  have bound : ((v+listBits w:Nat):ℝ) ≤ 300*(listBits w:ℝ)+(e:ℝ)+30 := by exact_mod_cast cap
  have lower := L 1 _ le_rfl pos R
  simp only [Nat.cast_one,one_mul] at lower
  have pos' : (1:ℝ) ≤ listBits w := by exact_mod_cast pos
  have wide : (listBits (w+1):ℝ) ≤ 4*(listBits w:ℝ) := by exact_mod_cast listBits_next w hw
  have A := mul_le_mul_of_nonneg_left large (by positivity : (0:ℝ) ≤ listBits w)
  have B := mul_le_mul_of_nonneg_left wide (le_max_right c 0)
  have C := mul_le_mul_of_nonneg_right (le_max_left c 0) (by positivity : (0:ℝ) ≤ listBits (w+1))
  nlinarith

/-- Lower bound also when a verifier merely distinguishes zero from nonzero residues. -/
theorem parity_nonzero_superlinear {F : Type} [Field F] [Fintype F] (two : (2:F)≠0) (c : ℝ) :
    ∀ᶠ w : Nat in atTop, ∀ {b : Wire} {n : Nat}
      (ι : Fin n → slots (.pair (queryWire w (2*w)) b)) (C : Circuit n),
      (∀ x, ((∑ y : Val b, if C.eval (inp _ ι (x,y)) then (1:F) else 0) ≠ 0) ↔
        oracle (w+1) (2*w+2) x=1) → c*listBits (w+1)<C.size+wd b := by
  classical
  let q := Fintype.card F
  filter_upwards [parity_network_superlinear two ((q:ℝ)*(6+6*max c 0))] with w H
  intro b n ι C ok
  let a := queryWire w (2*w)
  let f (x : Val a) : F := ∑ y : Val b, if C.eval (inp _ ι (x,y)) then (1:F) else 0
  obtain ⟨v,hv,V⟩ := witness_network (F:=F) ι C (f:=f) (fun _=>rfl)
  obtain ⟨s,hs,S⟩ := nonzero_network V
  have eq (x : Val a) : (if f x=0 then (0:F) else 1) = (oracle (w+1) (2*w+2) x :F) := by
    have ax : f x≠0 ↔ oracle (w+1) (2*w+2) x=1 := ok x
    unfold oracle at *
    split at ax <;> simp_all
  have lower := H s (by simpa only [eq] using S)
  have width : wd a=listBits (w+1) := query_width w
  rw [width] at hv hs
  have cap : s ≤ q*(listBits (w+1)+3*wd b+6*C.size+4) + q*listBits (w+1) := by
    apply hs.trans
    exact Nat.add_le_add (Nat.mul_le_mul (Nat.sub_le q 1) hv) (Nat.mul_le_mul_right _ (Nat.sub_le q 2))
  have cap' : (s:ℝ) ≤ (q:ℝ)*(listBits (w+1)+3*(wd b:ℝ)+6*(C.size:ℝ)+4) + (q:ℝ)*listBits (w+1) := by exact_mod_cast cap
  have pos : (1:ℝ) ≤ listBits (w+1) := by
    have pos : 1 ≤ listBits (w+1) := by unfold listBits; have := Nat.one_le_two_pow (n:=w+1); nlinarith
    exact_mod_cast pos
  by_contra! small
  have bound := mul_le_mul_of_nonneg_left small (show (0:ℝ) ≤ 6*q by positivity)
  have maxbound := mul_le_mul_of_nonneg_right (le_max_left c 0)
    (show (0:ℝ) ≤ 6*q*listBits (w+1) by positivity)
  have constbound := mul_le_mul_of_nonneg_left pos (show (0:ℝ) ≤ 4*q by positivity)
  have unused : (0:ℝ) ≤ (q:ℝ)*(wd b:ℝ) := by positivity
  nlinarith

end CollisionCandidate
#print axioms CollisionCandidate.parity_nonzero_superlinear
#print axioms CollisionCandidate.nonzero_network
