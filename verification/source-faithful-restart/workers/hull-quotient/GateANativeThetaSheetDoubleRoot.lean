import GateACuspRootAlgebra
import GateANodeCuspCoeff

/-!
Concrete doubled root charts: on the chain with 2N cusps take the Nth root of
its actual signed cusp section. The root transition is T², the same degree-two
transition as the doubled tau-side line. It is not the 2Nth-root cover.

The parameter q here is the actual chart parameter for that doubled chain
(q_X^(1/(2N)) when specialized to EtTh). No new parameter/constant-field
identification is inferred. These are actual formal charts and gluing, not yet
TempObj objects or a canonical source E.
-/
noncomputable section
open AlgebraicGeometry FormalSpectrum RestrictedLaurentSeries
universe u
namespace Iut.SourceFaithful.GateANativeThetaSheetDoubleRoot
open GateACuspRootAlgebra GateANodeCuspRoot GateANodeCuspTheta
open GateANodePolynomialBackward

variable (R : Type u) [CommRing R] [IsNoetherianRing R]
  (I : Ideal R) (q : R) (hq : q ∈ I) {N : ℕ} (hN : 0 < N)

/-- Signed coefficient of the actual doubled cusp section; root exponent stays N. -/
def doubledCoeff (i : ℤ) : annulusAlgebra R I q :=
  nodeCoeff R I q hq (show 0 < 2*N from Nat.mul_pos (by decide) hN) i

/-- Literal Nth-root chart over the actual doubled node. -/
abbrev DoubledRootAlg (i : ℤ) := RootAlg (doubledCoeff R I q hq hN i) N

/-- The actual doubled root multiplier, not a scalar fourth root of unity. -/
def doubledOverlapUnit : (RestrictedLaurentSeries R I)ˣ := overlapUnitT R I ^ 2

/-- The actual cusp transition exponent2N is the Nth power of T². -/
theorem doubledCoeff_transition (i : ℤ) :
    overlapQuotHom R I q (IsNoetherian.noetherian I) (doubledCoeff R I q hq hN i) =
      (doubledOverlapUnit R I : RestrictedLaurentSeries R I)^N *
        backwardMap R I q (IsNoetherian.noetherian I) (doubledCoeff R I q hq hN (i+1)) := by
  simpa only [doubledCoeff, doubledOverlapUnit, Units.val_pow_eq_pow_val, ← pow_mul] using
    nodeCoeff_transition R I q hq (show 0 < 2*N from Nat.mul_pos (by decide) hN) i

/-- Forward restriction of the actual doubled root chart. -/
def doubledForward (i : ℤ) :=
  forwardRoot (overlapQuotHom R I q (IsNoetherian.noetherian I))
    (doubledCoeff R I q hq hN i) N

/-- Adjacent backward restriction to the SAME actual overlap root algebra. -/
def doubledBackward (i : ℤ) := backwardRoot (doubledCoeff_transition R I q hq hN i)

/-- Sheet-dependent tautological coordinates satisfy ξ_i=T² ξ_(i+1). -/
theorem doubled_root_relation (i : ℤ) :
    doubledForward R I q hq hN i (AdjoinRoot.root _) =
      AdjoinRoot.of _ (doubledOverlapUnit R I : RestrictedLaurentSeries R I) *
        doubledBackward R I q hq hN i (AdjoinRoot.root _) :=
  forwardRoot_root_eq (doubledCoeff_transition R I q hq hN i)

/-- The actual doubled overlap ring isomorphism. -/
def doubledRootTransition (i : ℤ) := rootTransition (doubledCoeff_transition R I q hq hN i)

end Iut.SourceFaithful.GateANativeThetaSheetDoubleRoot
#print axioms Iut.SourceFaithful.GateANativeThetaSheetDoubleRoot.doubledCoeff
#print axioms Iut.SourceFaithful.GateANativeThetaSheetDoubleRoot.doubledOverlapUnit
#print axioms Iut.SourceFaithful.GateANativeThetaSheetDoubleRoot.doubledCoeff_transition
#print axioms Iut.SourceFaithful.GateANativeThetaSheetDoubleRoot.doubledForward
#print axioms Iut.SourceFaithful.GateANativeThetaSheetDoubleRoot.doubledBackward
#print axioms Iut.SourceFaithful.GateANativeThetaSheetDoubleRoot.doubled_root_relation
#print axioms Iut.SourceFaithful.GateANativeThetaSheetDoubleRoot.doubledRootTransition
#print axioms Iut.SourceFaithful.GateANativeThetaSheetDoubleRoot.DoubledRootAlg
