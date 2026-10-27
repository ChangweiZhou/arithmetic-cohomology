import ActualOriginalThetaResidueLocal
import ActualOriginalThetaDivisionChartIso

/-! SOURCE ONLY. Reuse the ORIGINAL already checked multiplication-cover
normalization chart, not a newly assumed algebraic source identification.
This is nativeR→k[E][1/PsiSq_eff]; the actual source-field/map/model comparison
still has to be composed and checked, keeping all components/marks. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.GateANativeMultiplicationChartBridge
attribute [local instance low] Classical.propDecidable
open NumberField Iut.LocalConstruct
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes ActualOriginalThetaQEvaluationPoints
open ActualOriginalThetaResidueLocal ActualOriginalThetaDivisionChartIso
open ActualOriginalThetaDivisionChartIntegral
universe u
variable (h27 : AffOrbicurve.CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (w : Index h27 D)

/-- Exact original native ring embedded into its existing marked division
normalization chart. No identification nativeR=full E affine ring is made. -/
def nativeToMultiplicationChart : (nativeAffine h27 D w).R →ₐ[K h27 D w]
    Loc (localCurve h27 D w).E (localCurve h27 D w).level := by
  let f : (nativeAffine h27 D w).R →ₐ[K h27 D w]
      normRing (localCurve h27 D w).E (localCurve h27 D w).level :=
    { toRingHom := nativeToDivision h27 D w
      commutes' := nativeToDivision_base h27 D w }
  exact (chartEquiv (localCurve h27 D w).E (localCurve h27 D w).level).symm.toAlgHom.comp f

/-- The original nativeToDivision inclusion is retained literally. -/
theorem nativeChart_value (r : (nativeAffine h27 D w).R) :
    chartEquiv (localCurve h27 D w).E (localCurve h27 D w).level
      (nativeToMultiplicationChart h27 D w r) =
      (show normRing (localCurve h27 D w).E (localCurve h27 D w).level from
        nativeToDivision h27 D w r) := by
  exact AlgEquiv.apply_symm_apply _ _

end Iut.SourceFaithful.GateANativeMultiplicationChartBridge
#print axioms Iut.SourceFaithful.GateANativeMultiplicationChartBridge.nativeToMultiplicationChart
#print axioms Iut.SourceFaithful.GateANativeMultiplicationChartBridge.nativeChart_value
