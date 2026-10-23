import GateANodeCuspTheta
/-!
# Gate A3: the signed cusp theta coefficients of the actual nodes and their transition law

Split out of `GateANodeCuspRoot` (unchanged statements and proofs, same namespace) so that the
coefficient law can be consumed by the formal root-chain gluing without importing the original
number-field base (`ActualNativeTateBase`), which `GateANodeCuspRoot` needs only for its final
`Original` specialization section.

* `nodeCoeff R I q hq hN i = (-1)^i · nodeCuspTheta` — the signed cusp theta coefficient of node `i`;
* `nodeCoeff_transition`: `overlapQuotHom θ_i = T^N · backwardMap θ_{i+1}` on the actual overlap,
  derived from `GateANodeCuspTheta.nodeCuspTheta_transition`.
-/
noncomputable section
open AlgebraicGeometry FormalSpectrum RestrictedLaurentSeries
universe u
namespace Iut.SourceFaithful.GateANodeCuspRoot
open GateANodeCuspTheta GateANodePolynomialBackward

/-- The integer sign `(-1)^i`. -/
def sgn (i : ℤ) : ℤ := if Even i then 1 else -1

theorem sgn_succ (i : ℤ) : sgn (i + 1) = -sgn i := by
  unfold sgn
  by_cases h : Even i <;> simp [h]

variable (R : Type u) [CommRing R] [IsNoetherianRing R] (I : Ideal R) (q : R)
  (hq : q ∈ I) {N : ℕ} (hN : 0 < N)

/-- The signed cusp theta coefficient of node `i`. -/
def nodeCoeff (i : ℤ) : annulusAlgebra R I q :=
  (sgn i : annulusAlgebra R I q) * nodeCuspTheta R I q hq hN

/-- **Transition law of the node coefficients** across the actual node overlap. -/
theorem nodeCoeff_transition (i : ℤ) :
    overlapQuotHom R I q (IsNoetherian.noetherian I) (nodeCoeff R I q hq hN i) =
      ((overlapUnitT R I : (RestrictedLaurentSeries R I)ˣ) : _) ^ N *
        backwardMap R I q (IsNoetherian.noetherian I) (nodeCoeff R I q hq hN (i + 1)) := by
  rw [nodeCoeff, nodeCoeff, map_mul, map_mul, map_intCast, map_intCast,
    nodeCuspTheta_transition R I q (IsNoetherian.noetherian I) hq hN, sgn_succ]
  change _ = (X R I 1) ^ N * _
  push_cast
  ring

end Iut.SourceFaithful.GateANodeCuspRoot
#print axioms Iut.SourceFaithful.GateANodeCuspRoot.nodeCoeff_transition
