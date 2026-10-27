import ActualOriginalThetaDivisionChartResidue
import Iut.SourceFaithful.Algebra.TateFractionMorphism

/-! SOURCE ONLY. Uniqueness on the ORIGINAL division normalization from its
literal x(Q),y(Q) values. The already checked chart equivalence and localization
universal property supply this, with no model/marking comparison assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.GateAFiniteThetaNormalizationResidue
attribute [local instance low] Classical.propDecidable
open WeierstrassCurve Polynomial Iut.Anabelian.Genuine
open ActualOriginalThetaDivisionChartField ActualOriginalThetaDivisionChartIntegral
open ActualOriginalThetaDivisionChartIso ActualOriginalThetaDivisionChartResidue
variable {k S : Type*} [Field k] [CharZero k] [CommRing S] [Algebra k S]
  (E : WeierstrassCurve k) [E.IsElliptic] (n : ℕ)

abbrev normX : normRing E n := ⟨divisionX E n,divisionX_mem E n⟩
abbrev normY : normRing E n := ⟨divisionY E n,divisionY_mem E n⟩

/-- Actual normalization evaluations with the same original coordinates agree
on the WHOLE ring, including the inverted original PsiSq denominator. -/
theorem normalization_hom_ext {a b : normRing E n →ₐ[k] S}
    (hx : a (normX E n)=b (normX E n))
    (hy : a (normY E n)=b (normY E n)) : a=b := by
  let fa := a.comp (chartEquiv E n).toAlgHom
  let fb := b.comp (chartEquiv E n).toAlgHom
  have hp : fa.comp (Algebra.algHom k E.toAffine.CoordinateRing (Loc E n)) =
      fb.comp (Algebra.algHom k E.toAffine.CoordinateRing (Loc E n)) := by
    apply GateAKernels.TateFraction.algHom_ext E
    · simp only [fa,fb,AlgHom.comp_apply,Algebra.algHom_apply,
        AlgEquiv.toAlgHom_eq_coe,AlgEquiv.coe_toAlgHom]
      change a (chartEquiv E n (algebraMap E.toAffine.CoordinateRing (Loc E n)
        (GateAKernels.TateFraction.xGen E))) =
        b (chartEquiv E n (algebraMap E.toAffine.CoordinateRing (Loc E n)
          (GateAKernels.TateFraction.xGen E)))
      have hg : GateAKernels.TateFraction.xGen E =
          Affine.CoordinateRing.mk E.toAffine (C (X : k[X])) := rfl
      have he : algebraMap E.toAffine.CoordinateRing (Loc E n)
          (GateAKernels.TateFraction.xGen E) = (chartEquiv E n).symm (normX E n) := by
        rw [hg]
        exact (chartEquiv_symm_x E n).symm
      simpa only [he,AlgEquiv.apply_symm_apply] using hx
    · simp only [fa,fb,AlgHom.comp_apply,Algebra.algHom_apply,
        AlgEquiv.toAlgHom_eq_coe,AlgEquiv.coe_toAlgHom]
      change a (chartEquiv E n (algebraMap E.toAffine.CoordinateRing (Loc E n)
        (GateAKernels.TateFraction.yGen E))) =
        b (chartEquiv E n (algebraMap E.toAffine.CoordinateRing (Loc E n)
          (GateAKernels.TateFraction.yGen E)))
      have hg : GateAKernels.TateFraction.yGen E =
          Affine.CoordinateRing.mk E.toAffine (X : k[X][X]) := rfl
      have he : algebraMap E.toAffine.CoordinateRing (Loc E n)
          (GateAKernels.TateFraction.yGen E) = (chartEquiv E n).symm (normY E n) := by
        rw [hg]
        exact (chartEquiv_symm_y E n).symm
      simpa only [he,AlgEquiv.apply_symm_apply] using hy
  have hf : fa=fb := IsLocalization.algHom_ext (Submonoid.powers (sElem E n)) hp
  apply AlgHom.ext
  intro r
  have he := AlgHom.congr_fun hf ((chartEquiv E n).symm r)
  simpa only [fa,fb,AlgHom.comp_apply,AlgEquiv.toAlgHom_eq_coe,
    AlgEquiv.coe_toAlgHom,AlgEquiv.apply_symm_apply] using he

/-- The exact original chart evaluation for an actual non-punctured point.
This uses the already proved chart, not a separately supplied residue map. -/
def pointNormalizationEvaluation (P : E.toAffine.Point)
    (hN : effLevel n • P ≠ 0) : normRing E n →ₐ[k] k :=
  match P,hN with
  | .zero,h => by
      change effLevel n • (0 : E.toAffine.Point) ≠ 0 at h
      exact (h (nsmul_zero _)).elim
  | .some _ _ hP,h => pointEval E n hP h

theorem pointNormalizationEvaluation_x (P : E.toAffine.Point)
    (hN : effLevel n • P ≠ 0) :
    pointNormalizationEvaluation E n P hN (normX E n)=Iut.Anabelian.ptX P := by
  cases P with
  | zero =>
    change effLevel n • (0 : E.toAffine.Point) ≠ 0 at hN
    exact (hN (nsmul_zero _)).elim
  | some x y hP => exact pointEval_x E n hP hN

theorem pointNormalizationEvaluation_y (P : E.toAffine.Point)
    (hN : effLevel n • P ≠ 0) :
    pointNormalizationEvaluation E n P hN (normY E n)=Iut.Anabelian.ptY P := by
  cases P with
  | zero =>
    change effLevel n • (0 : E.toAffine.Point) ≠ 0 at hN
    exact (hN (nsmul_zero _)).elim
  | some x y hP => exact pointEval_y E n hP hN

/-- The EXISTING constructed rational residue is this exact normalization
map on every element, not merely an abstract point with matching coordinates. -/
theorem constructed_residue_evaluation (P : E.toAffine.Point)
    (hN : effLevel n • P ≠ 0) (r : DivRing E n) :
    (pointResidueOfPoint E n P hN).1.2.1
      (Ideal.Quotient.mk (pointResidueOfPoint E n P hN).1.1 r) =
      pointNormalizationEvaluation E n P hN (toNorm E n r) := by
  cases P with
  | zero =>
    change effLevel n • (0 : E.toAffine.Point) ≠ 0 at hN
    exact (hN (nsmul_zero _)).elim
  | some x y hP =>
    change (chartRationalResidue E n hP hN).2.1
      (Ideal.Quotient.mk (chartRationalResidue E n hP hN).1 r) = _
    exact chartRationalResidue_apply E n hP hN r

end Iut.SourceFaithful.GateAFiniteThetaNormalizationResidue
#print axioms Iut.SourceFaithful.GateAFiniteThetaNormalizationResidue.normalization_hom_ext

#print axioms Iut.SourceFaithful.GateAFiniteThetaNormalizationResidue.pointNormalizationEvaluation
#print axioms Iut.SourceFaithful.GateAFiniteThetaNormalizationResidue.pointNormalizationEvaluation_x
#print axioms Iut.SourceFaithful.GateAFiniteThetaNormalizationResidue.pointNormalizationEvaluation_y
#print axioms Iut.SourceFaithful.GateAFiniteThetaNormalizationResidue.constructed_residue_evaluation
