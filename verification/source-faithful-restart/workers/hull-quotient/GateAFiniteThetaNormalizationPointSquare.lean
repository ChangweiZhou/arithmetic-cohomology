import GateAFiniteThetaNormalizationResidue
import GateAFiniteThetaNativeSourceOpen

/-! Generic exact normalization/marked-point square. No original D or model premise. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.GateAFiniteThetaNativeResidueSquare
attribute [local instance low] Classical.propDecidable
open WeierstrassCurve Polynomial Iut.Anabelian Iut.Anabelian.Genuine
open ActualOriginalThetaDivisionChartField ActualOriginalThetaDivisionChartIntegral
open ActualOriginalThetaDivisionChartIso ActualOriginalThetaDivisionChartResidue
open GateAFiniteThetaNativeSourceOpen GateAFiniteThetaNormalizationResidue
section OriginalChart
variable {k R : Type*} [Field k] [CharZero k] [CommRing R] [Algebra k R]
  (E : WeierstrassCurve k) [E.IsElliptic] (n : ℕ)

def sourceNormalizationEvaluation (g : E.toAffine.CoordinateRing →ₐ[k] R)
    (e : SourcePuncturedRing E n g →ₐ[k] k) : normRing E n →ₐ[k] k :=
  (e.comp (originalPunctureMap E n g)).comp (chartEquiv E n).symm.toAlgHom

/-- The original normalization comparison is DERIVED from coordinates and
its checked chart, rather than postulated as a model-equivalence field. -/
theorem sourceNormalizationEvaluation_eq_point
    (g : E.toAffine.CoordinateRing →ₐ[k] R)
    (e : SourcePuncturedRing E n g →ₐ[k] k)
    (P : E.toAffine.Point) (hN : effLevel n • P ≠ 0)
    (hx : e (algebraMap R (SourcePuncturedRing E n g)
      (g (GateAKernels.TateFraction.xGen E)))=ptX P)
    (hy : e (algebraMap R (SourcePuncturedRing E n g)
      (g (GateAKernels.TateFraction.yGen E)))=ptY P) :
    sourceNormalizationEvaluation E n g e = pointNormalizationEvaluation E n P hN := by
  apply normalization_hom_ext E n
  · rw [pointNormalizationEvaluation_x]
    change e (originalPunctureMap E n g ((chartEquiv E n).symm (normX E n)))=ptX P
    rw [chartEquiv_symm_x,originalPunctureMap_coordinate]
    have hg : GateAKernels.TateFraction.xGen E =
        Affine.CoordinateRing.mk E.toAffine (C (X : k[X])) := rfl
    simpa only [hg] using hx
  · rw [pointNormalizationEvaluation_y]
    change e (originalPunctureMap E n g ((chartEquiv E n).symm (normY E n)))=ptY P
    rw [chartEquiv_symm_y,originalPunctureMap_coordinate]
    have hg : GateAKernels.TateFraction.yGen E =
        Affine.CoordinateRing.mk E.toAffine (X : k[X][X]) := rfl
    simpa only [hg] using hy
/-- Literal normalization-chart evaluation square, before original data are substituted. -/
theorem sourceNormalizationEvaluation_chart
    (g : E.toAffine.CoordinateRing →ₐ[k] R)
    (e : SourcePuncturedRing E n g →ₐ[k] k) (a : Loc E n) :
    sourceNormalizationEvaluation E n g e (chartEquiv E n a) =
      e (originalPunctureMap E n g a) := by
  change e (originalPunctureMap E n g ((chartEquiv E n).symm (chartEquiv E n a))) = _
  rw [AlgEquiv.symm_apply_apply]

end OriginalChart

end Iut.SourceFaithful.GateAFiniteThetaNativeResidueSquare
#print axioms Iut.SourceFaithful.GateAFiniteThetaNativeResidueSquare.sourceNormalizationEvaluation
#print axioms Iut.SourceFaithful.GateAFiniteThetaNativeResidueSquare.sourceNormalizationEvaluation_eq_point
#print axioms Iut.SourceFaithful.GateAFiniteThetaNativeResidueSquare.sourceNormalizationEvaluation_chart
