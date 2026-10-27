import GateAThetaObjectSignedSection

/-!
UNVERIFIED source draft. The genuine generic restriction of the SAME root-open
chart: only the original base parameter is inverted. Its original signed
coordinate is a unit because xy=rho and the original vertical tau is a monomial.
No new puncture, replacement field, source-cover identification or TempObj is
postulated. Global chart gluing and the original model comparison remain open.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open AlgebraicGeometry FormalSpectrum RestrictedLaurentSeries
universe u
namespace Iut.SourceFaithful.GateAThetaObjectGenericSection
open NumberField Iut.LocalConstruct ActualNativeTateBase
open GateACuspRootAlgebra GateANativeThetaSheetRootOpen GateANativeThetaSheetTauRatio
open GateAThetaObjectSignedSection
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)
  {N : ℕ} (hN : 0 < N) (i : ℤ)

/-- The actual node map to its original root-open chart. -/
def nodeToOpen : annulusAlgebra (Integers D w) (maximalIdeal D w)
    (parameter D w htwo hw) →+* RootOpen D w htwo hw hN i :=
  (algebraMap (OriginalRootRing D w htwo hw hN i)
    (RootOpen D w htwo hw hN i)).comp (AdjoinRoot.of _)

/-- The image of the SAME base parameter; no theta divisor is added. -/
def rhoOpen : RootOpen D w htwo hw hN i :=
  nodeToOpen D w htwo hw hN i
    (algebraMap (Integers D w) _ (parameter D w htwo hw))

/-- The ordinary generic restriction obtained by inverting the base parameter. -/
abbrev GenericRootOpen := Localization.Away (rhoOpen D w htwo hw hN i)

def nodeToGeneric : annulusAlgebra (Integers D w) (maximalIdeal D w)
    (parameter D w htwo hw) →+* GenericRootOpen D w htwo hw hN i :=
  (algebraMap (RootOpen D w htwo hw hN i)
    (GenericRootOpen D w htwo hw hN i)).comp (nodeToOpen D w htwo hw hN i)

lemma rho_isUnit : IsUnit (nodeToGeneric D w htwo hw hN i
    (algebraMap (Integers D w) _ (parameter D w htwo hw))) :=
  IsLocalization.Away.algebraMap_isUnit (rhoOpen D w htwo hw hN i)

/-- Both original node coordinates become units from xy=rho alone. -/
lemma nodeCoordinates_isUnit :
    IsUnit (nodeToGeneric D w htwo hw hN i
      (overlapX (Integers D w) (maximalIdeal D w) (parameter D w htwo hw))) ∧
    IsUnit (nodeToGeneric D w htwo hw hN i
      (overlapY (Integers D w) (maximalIdeal D w) (parameter D w htwo hw))) := by
  have h := congrArg (nodeToGeneric D w htwo hw hN i)
    (overlapX_mul_overlapY (Integers D w) (maximalIdeal D w) (parameter D w htwo hw))
  rw [map_mul] at h
  have hu := rho_isUnit D w htwo hw hN i
  rw [← h] at hu
  exact ⟨isUnit_of_mul_isUnit_left hu, isUnit_of_mul_isUnit_right hu⟩

/-- The literal original vertical coefficient, not a supplied unit premise. -/
lemma tau_isUnit : IsUnit (nodeToGeneric D w htwo hw hN i (tauCoeff D w htwo hw i)) := by
  have hr := rho_isUnit D w htwo hw hN i
  obtain ⟨hx, hy⟩ := nodeCoordinates_isUnit D w htwo hw hN i
  by_cases hi : 0 ≤ i
  · simpa only [tauCoeff, ActualQuadraticThetaDivisor.localEquation, if_pos hi,
      GateANodePolynomialForward.nodePolynomialMap, map_mul, map_pow,
      MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      if_neg (by decide : (1 : Fin 2) ≠ 0)] using
      (hr.pow (i^2).toNat).mul (hy.pow (2*i+1).toNat)
  · simpa only [tauCoeff, ActualQuadraticThetaDivisor.localEquation, if_neg hi,
      GateANodePolynomialForward.nodePolynomialMap, map_mul, map_pow,
      MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', if_pos rfl] using
      (hr.pow ((i+1)^2).toNat).mul (hx.pow (-(2*i+1)).toNat)

/-- The actual signed coordinate is a unit on the genuine generic root-open. -/
lemma signedCoordinate_isUnit : IsUnit
    (algebraMap (RootOpen D w htwo hw hN i) (GenericRootOpen D w htwo hw hN i)
      (signedCoordinate D w htwo hw hN i)) := by
  have h := congrArg
    (algebraMap (RootOpen D w htwo hw hN i) (GenericRootOpen D w htwo hw hN i))
    (signedCoordinate_mul_xi D w htwo hw hN i)
  rw [map_mul] at h
  have hu := tau_isUnit D w htwo hw hN i
  change IsUnit ((algebraMap (RootOpen D w htwo hw hN i)
    (GenericRootOpen D w htwo hw hN i))
    (algebraMap (OriginalRootRing D w htwo hw hN i) (RootOpen D w htwo hw hN i)
      (AdjoinRoot.of _ (tauCoeff D w htwo hw i)))) at hu
  rw [← h] at hu
  exact isUnit_of_mul_isUnit_left hu
end Iut.SourceFaithful.GateAThetaObjectGenericSection
#print axioms Iut.SourceFaithful.GateAThetaObjectGenericSection.nodeCoordinates_isUnit
#print axioms Iut.SourceFaithful.GateAThetaObjectGenericSection.signedCoordinate_isUnit
