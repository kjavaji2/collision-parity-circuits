import CollisionWiring
import OAI.LinearAlgebra.MatrixExponent.Network.Dense

open CircuitLowerBound OAI.LinearAlgebra.MatrixExponent
open scoped Classical

namespace CollisionWiring.Layout

/-- Realize the semantic pin relation by a trivalent network over any field, at
linear cost in the physical circuit interface. The oracle and signs are external. -/
theorem pin_network {n : Nat} (layout : Layout n) (m d : Nat) (hd : 2 ≤ d)
    (F : Type) [Field F] (a : Wire) (ι : Fin n → slots a) :
    ∃ v ≤ wd a + 6 * (3+38*(m*d)) + 4,
      Net F a .unit (fun x _ => if layout.Consistent m d (inp a ι x) then 1 else 0) v := by
  obtain ⟨v, hv, net⟩ := circuit_net (F := F) a ι (layout.relation m d).compile
  have := layout.linear_size m d hd
  refine ⟨v, by omega, ?_⟩
  simpa only [layout.circuit_correct] using net

end CollisionWiring.Layout

#print axioms CollisionWiring.Layout.pin_network

namespace CollisionWiring
open OAI.LinearAlgebra.MatrixExponent

/-- Product of bit weights on the native word type. At length zero the factor
is the normalization scalar, including when the scalar is zero. -/
def wordWeight {F : Type} [Field F] (factor : Bool → F) (scale : F) :
    (m : Nat) → Val (OAI.LinearAlgebra.MatrixExponent.word m) → F
  | 0, _ => scale
  | m+1, z => factor z.1 * wordWeight factor scale m z.2

theorem wordWeight_net {F : Type} [Field F] (factor : Bool → F) (scale : F) (m : Nat) :
    Net F (OAI.LinearAlgebra.MatrixExponent.word m) .unit
      (fun z _ => wordWeight factor scale m z) (m+1) := by
  induction m with
  | zero => exact .table _ _ _ (by decide)
  | succ m ih =>
    have digit := Net.table (F := F) .bit .unit (fun b _ => factor b) (by decide)
    have h := (digit.par ih).post (Rewire.unit' .unit)
    simpa only [wordWeight, Nat.add_comm 1 (m+1)] using h

/-- Sum the hidden pins, multiplying by a witness weight and exactly one oracle.
The cost explicitly counts the vertices of both supplied networks. -/
theorem contract_once {F : Type} [Field F] {x h q : Wire}
    {check : Val x → Val (.pair h q) → F} {weight : Val h → F} {oracle : Val q → F}
    {c s e : Nat}
    (checker : Net F (.pair x (.pair h q)) .unit (fun z _ => check z.1 z.2) c)
    (weights : Net F h .unit (fun z _ => weight z) s)
    (query : Net F q .unit (fun z _ => oracle z) e) :
    Net F x .unit
      (fun z _ => ∑ t : Val (.pair h q), check z t * (weight t.1 * oracle t.2))
      ((c + wd (.pair h q)) + (s+e)) := by
  exact checker.curry.comp ((weights.par query).post (Rewire.unit' .unit))

/-- Direct consumer of the all-width pin theorem. Hiding candidate and query
pins still charges just one copy of the oracle, for arbitrary field weights. -/
theorem Layout.weighted_pin_network {n : Nat} (layout : Layout n) (m d : Nat) (hd : 2 ≤ d)
    {F : Type} [Field F] (x h q : Wire) (ι : Fin n → slots (.pair x (.pair h q)))
    {weight : Val h → F} {oracle : Val q → F} {s e : Nat}
    (weights : Net F h .unit (fun z _ => weight z) s)
    (query : Net F q .unit (fun z _ => oracle z) e) :
    ∃ v ≤ wd (.pair x (.pair h q)) + 6*(3+38*(m*d)) + 4 + wd (.pair h q) + (s+e),
      Net F x .unit (fun z _ => ∑ t : Val (.pair h q),
        (if layout.Consistent m d (inp _ ι (z,t)) then (1 : F) else 0) *
          (weight t.1 * oracle t.2)) v := by
  obtain ⟨c, hc, net⟩ := layout.pin_network m d hd F (.pair x (.pair h q)) ι
  refine ⟨(c + wd (.pair h q)) + (s+e), by omega, ?_⟩
  exact contract_once (check := fun z t =>
    if layout.Consistent m d (inp _ ι (z,t)) then (1 : F) else 0) net weights query

end CollisionWiring

#print axioms CollisionWiring.Layout.weighted_pin_network
#print axioms CollisionWiring.wordWeight_net
