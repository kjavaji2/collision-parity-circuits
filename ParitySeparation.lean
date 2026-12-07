import ParityUpper
import FieldSupport

open OAI.LinearAlgebra.MatrixExponent CircuitLowerBound Filter
open scoped Classical
namespace CollisionCandidate

/-- Both halves refer to exactly the same collision-parity language and physical input,
charge every guessed input bit, and allow arbitrary reuse of every earlier gate. -/
theorem collision_parity_separation {F : Type} [Field F] [Fintype F] (two : (2:F)≠0) (c : ℝ) :
    ∀ᶠ w : Nat in atTop,
      (∃ (b : Wire) (n : Nat) (ι : Fin n ≃ slots (.pair (queryWire w (2*w)) b)) (C : Circuit n),
        C.size + wd b ≤ 40*listBits (w+1) ∧
        WitnessComputes (ZMod 2) _ b ι C (fun x => (oracle (w+1) (2*w+2) x : ZMod 2))) ∧
      (∀ {b : Wire} {n : Nat} (ι : Fin n → slots (.pair (queryWire w (2*w)) b)) (C : Circuit n),
        WitnessComputes F _ b ι C (fun x => (oracle (w+1) (2*w+2) x : F)) →
        c * listBits (w+1) < C.size + wd b) := by
  filter_upwards [parity_superlinear two c] with w hw
  refine ⟨?_,hw⟩
  obtain ⟨n,ι,C,hc,h⟩ := parity_upper (w+1) (2*w+2) (by omega)
  refine ⟨_,n,ι,C,?_,h⟩
  simp only [wd,wd_word]
  unfold listBits
  have p := Nat.one_le_two_pow (n:=w+1)
  have width : 2*(w+1) = 2*w+2 := by omega
  rw [width]
  have big := Nat.mul_le_mul_left (2*w+2) p
  nlinarith

end CollisionCandidate
#print axioms CollisionCandidate.collision_parity_separation
