import FieldTransfer
import OAI.LinearAlgebra.MatrixExponent.AdjacentDuplicates
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open OAI.LinearAlgebra.MatrixExponent CircuitLowerBound Filter
open scoped Classical
namespace CollisionCandidate

theorem listBits_next (w : Nat) (hw : 1 ≤ w) :
    listBits (w+1) ≤ 4*listBits w := by
  unfold listBits
  rw [Nat.pow_succ]
  have := Nat.mul_le_mul_right (2^w) hw
  nlinarith

/-- One oracle call and explicit accounting for its hidden bits and every auxiliary vertex. -/
theorem realizes_of_parity {F : Type} [Field F] (two : (2:F) ≠ 0) (w : Nat) (hw : 1≤w)
    {b : Wire} {n : Nat} (ι : Fin n → slots (.pair (queryWire w (2*w)) b)) (C : Circuit n)
    (spec : WitnessComputes F _ b ι C (fun x => (oracle (w+1) (2*w+2) x : F))) :
    ∃ m ≤ 300 * listBits w + 6 * (C.size + wd b) + 30, Realizes F w 1 m := by
  obtain ⟨e,he,Q⟩ := witness_network ι C spec
  obtain ⟨v,hv,N⟩ := transfer_size two w (2*w) (by omega)
    (Nat.pow_le_pow_right (by decide) (by omega)) Q
  refine ⟨v + 1*listBits w, ?_, v, ?_, rfl⟩
  · simp only [allWires, hiddenWire, queryWire, dataWire, wd, wd_tree, wd_word,
      Nat.pow_succ] at hv he
    unfold listBits
    have pos := Nat.mul_le_mul_right (2^w) hw
    ring_nf at he hv pos ⊢
    omega
  · have P := N.pre (Rewire.unit (dataWire w (2*w)))
    simpa only [distinctPower,mul_one] using P

/-- No linear-size exact odd-field witness circuits for even collision parity at the
widened physical interface. Input width is exactly listBits (w+1). -/
theorem parity_superlinear {F : Type} [Field F] [Fintype F] (two : (2:F) ≠ 0) (c : ℝ) :
    ∀ᶠ w : Nat in atTop, ∀ {b : Wire} {n : Nat}
      (ι : Fin n → slots (.pair (queryWire w (2*w)) b)) (C : Circuit n),
      WitnessComputes F _ b ι C (fun x => (oracle (w+1) (2*w+2) x : F)) →
      c * listBits (w+1) < C.size + wd b := by
  obtain ⟨σ,hσ,hev⟩ := BatchDescent.manyList F
  have tend : Tendsto (fun w : Nat => (w:ℝ)^σ) atTop atTop :=
    (tendsto_rpow_atTop hσ).comp tendsto_natCast_atTop_atTop
  filter_upwards [hev, tend.eventually_ge_atTop (1000 + 72*max c 0), eventually_ge_atTop 1]
    with w H large hw
  intro b n ι C hC
  obtain ⟨v,hv,N⟩ := realizes_of_parity two w hw ι C hC
  have pos : 1 ≤ listBits w := by
    unfold listBits
    have := Nat.one_le_two_pow (n:=w)
    nlinarith
  have h := H 1 v le_rfl pos N
  simp only [Nat.cast_one,one_mul] at h
  have hv' : (v:ℝ) ≤ 300*(listBits w:ℝ) + 6*((C.size:ℝ)+(wd b:ℝ))+30 := by exact_mod_cast hv
  have pos' : (1:ℝ) ≤ listBits w := by exact_mod_cast pos
  have wide : (listBits (w+1):ℝ) ≤ 4*(listBits w:ℝ) := by exact_mod_cast listBits_next w hw
  have h1 := mul_le_mul_of_nonneg_left large (by positivity : (0:ℝ) ≤ listBits w)
  have h2 := mul_le_mul_of_nonneg_left wide (le_max_right c 0)
  have h3 := mul_le_mul_of_nonneg_right (le_max_left c 0) (by positivity : (0:ℝ) ≤ listBits (w+1))
  nlinarith

end CollisionCandidate
#print axioms CollisionCandidate.parity_superlinear
