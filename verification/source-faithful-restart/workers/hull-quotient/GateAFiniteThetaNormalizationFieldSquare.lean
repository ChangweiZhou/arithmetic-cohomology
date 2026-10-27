import GateAFiniteThetaNormalizationResidue
import GateAFiniteThetaSourceOpenField
import GateAFiniteThetaSourceFieldFiniteness

/-! SOURCE ONLY. Bind the finite-extension candidate field map to the literal
native-source-open map before invoking any finiteness theorem. No compatibility
square is an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.GateAFiniteThetaNormalizationFieldSquare
open WeierstrassCurve Polynomial Iut.Anabelian.Genuine
open ActualOriginalThetaDivisionChartField ActualOriginalThetaDivisionChartIntegral
open ActualOriginalThetaDivisionChartIso GateAFiniteThetaNormalizationResidue
open GateAFiniteThetaNativeSourceOpen GateAFiniteThetaSourceOpenField
open GateAFiniteThetaOriginalCoordinateAssembly GateAFiniteThetaSourceFieldFiniteness
attribute [local instance low] Classical.propDecidable
variable {k R : Type*} [Field k] [CharZero k] [CommRing R] [IsDomain R] [Algebra k R]
  (E : WeierstrassCurve k) [E.IsElliptic] (n : ℕ)

/-- The ORIGINAL normalization's actual inclusion into its division field. -/
def normalizationFieldInclusion : normRing E n →ₐ[k] QFieldX E n where
  toRingHom := (normRing E n).val.toRingHom
  commutes' _ := rfl

/-- Equality on the WHOLE normalization, derived from the two literal
coordinate formulas and localization uniqueness. -/
theorem normalizationField_square
    (g : E.toAffine.CoordinateRing →ₐ[k] R) (hg : Function.Injective g) :
    (coordinateFieldMap E n g hg).comp (normalizationFieldInclusion E n) =
      ((punctureFieldMap E n g (originalPuncture_ne_zero E n g hg)).comp
        (originalPunctureMap E n g)).comp (chartEquiv E n).symm.toAlgHom := by
  apply normalization_hom_ext E n
  · change coordinateFieldMap E n g hg (divisionX E n) = _
    rw [coordinateFieldMap_x]
    change _ = punctureFieldMap E n g _
      (originalPunctureMap E n g ((chartEquiv E n).symm (normX E n)))
    rw [chartEquiv_symm_x,originalPunctureMap_coordinate,punctureFieldMap_value]
    rfl
  · change coordinateFieldMap E n g hg (divisionY E n) = _
    rw [coordinateFieldMap_y]
    change _ = punctureFieldMap E n g _
      (originalPunctureMap E n g ((chartEquiv E n).symm (normY E n)))
    rw [chartEquiv_symm_y,originalPunctureMap_coordinate,punctureFieldMap_value]
    rfl

open NumberField Iut.LocalConstruct ActualHolomorphicPrimeStrip
open ActualThetaKummerSourceTypes ActualOriginalThetaQEvaluationPoints
open ActualOriginalThetaResidueLocal GateANativeMultiplicationChartBridge
variable (h27 : AffOrbicurve.CanLift27.{0}) (D : Iut.SourceFaithful.ThetaData h27)
  (w : Index h27 D)
variable [Algebra (K h27 D w) R]

/-- The finite-extension candidate restricts to EXACTLY the source-open beta
on the ORIGINAL native ring. In particular it cannot silently replace beta
by a second independently chosen field embedding. -/
theorem nativeSourceFieldMap_square
    (g : (localCurve h27 D w).E.toAffine.CoordinateRing →ₐ[K h27 D w] R)
    (hg : Function.Injective g) (r : (nativeAffine h27 D w).R) :
    nativeSourceFieldMap (localCurve h27 D w).E (localCurve h27 D w).level
      (localCurve h27 D w).M g hg
      ((nativeCoordinateEquiv h27 D w r).val) =
    punctureFieldMap (localCurve h27 D w).E (localCurve h27 D w).level g
      (originalPuncture_ne_zero _ _ g hg) (nativeSourceOpenMap h27 D w g r) := by
  have h := AlgHom.congr_fun
    (normalizationField_square (localCurve h27 D w).E (localCurve h27 D w).level g hg)
    (show normRing (localCurve h27 D w).E (localCurve h27 D w).level from
      nativeToDivision h27 D w r)
  have hc := nativeChart_value h27 D w r
  change _ = _ at h
  change _ = _
  simpa only [AlgHom.comp_apply,AlgEquiv.toAlgHom_eq_coe,AlgEquiv.coe_toAlgHom,
    ← hc,AlgEquiv.symm_apply_apply] using h

end Iut.SourceFaithful.GateAFiniteThetaNormalizationFieldSquare
#print axioms Iut.SourceFaithful.GateAFiniteThetaNormalizationFieldSquare.normalizationFieldInclusion
#print axioms Iut.SourceFaithful.GateAFiniteThetaNormalizationFieldSquare.normalizationField_square
#print axioms Iut.SourceFaithful.GateAFiniteThetaNormalizationFieldSquare.nativeSourceFieldMap_square
