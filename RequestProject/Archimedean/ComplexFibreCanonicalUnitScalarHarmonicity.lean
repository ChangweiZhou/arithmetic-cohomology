module

public import RequestProject.Archimedean.ChartUnitScalarHarmonicity
public import RequestProject.Archimedean.ComplexFibreCanonicalScalarPairing

/-!
# Local scalar harmonicity on the original complex fibre

This file specializes the local analytic bridge to the
genuine pulled-back structure sheaf, its original frame chart, its actual
canonical unit coefficient, and its actual canonical unit metric.

The supplied open `U` lies inside that frame chart's actual target. No
replacement line bundle, assumed trivialization, surrogate metric,
independent unit-norm premise, or assumed scalar harmonicity is used.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Set
open ArithCoh.Curves
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance scalarHarmonicityPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The canonical pairing supplies the exact coefficient identity needed
for scalarization on the genuine target, by evaluating the pairing at `1,1`. -/
theorem complexFibreCanonicalUnitMetric_mul_star_coefficient
    (i : ComplexFibreLineFrameChartIndex C σ O) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i).target) :
    ((complexFibreCanonicalUnitMetric C σ hSmooth).weight i z : ℂ) *
      star (complexFibreCanonicalUnitCoefficient C σ hSmooth i z) *
      complexFibreCanonicalUnitCoefficient C σ hSmooth i z = 1 := by
  simpa only [mul_one, star_one, one_mul] using
    complexFibreCanonicalUnitMetric_scalar_pairing C σ hSmooth i z hz 1 1

/-- A smooth original line coefficient satisfying the weighted equation
has literally zero Euclidean Laplacian after division by its genuine
canonical unit coefficient. All geometry is the original complex fibre. -/
theorem complexFibreCanonicalUnitScalar_localEuclideanLaplacian_eq_zero
    (i : ComplexFibreLineFrameChartIndex C σ O)
    {U : Set ℂ} (hU : IsOpen U)
    (hUtarget : U ⊆ (complexFibreLineFrameChart C σ hSmooth O i).target)
    {s Q : ℂ → ℂ} (hs : ContDiffOn ℝ ∞ s U)
    (hQ : AnalyticOnNhd ℂ Q U)
    (hsQ : EqOn (localDbar s)
      (fun z => star (Q z) /
        ((complexFibreCanonicalUnitMetric C σ hSmooth).weight i z : ℂ)) U)
    {z : ℂ} (hz : z ∈ U) :
    localEuclideanLaplacian
      (fun w => s w / complexFibreCanonicalUnitCoefficient C σ hSmooth i w) z = 0 := by
  have he : AnalyticOnNhd ℂ (complexFibreCanonicalUnitCoefficient C σ hSmooth i) U :=
    (complexFibreCanonicalUnitCoefficient_analyticOnNhd C σ hSmooth i).mono hUtarget
  have he0 : ∀ w ∈ U, complexFibreCanonicalUnitCoefficient C σ hSmooth i w ≠ 0 := by
    intro w hw
    exact complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth i w (hUtarget hw)
  have hunit : ∀ w ∈ U,
      ((complexFibreCanonicalUnitMetric C σ hSmooth).weight i w : ℂ) *
        star (complexFibreCanonicalUnitCoefficient C σ hSmooth i w) *
        complexFibreCanonicalUnitCoefficient C σ hSmooth i w = 1 := by
    intro w hw
    exact complexFibreCanonicalUnitMetric_mul_star_coefficient C σ hSmooth i (hUtarget hw)
  exact localEuclideanLaplacian_div_eq_zero_of_unitMetric hU
    (hs.of_le (show ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from
      WithTop.coe_le_coe.mpr le_top)) he he0 hQ hunit hsQ hz

/-- Setwise form of the same literal zero-Laplacian conclusion. -/
theorem complexFibreCanonicalUnitScalar_localEuclideanLaplacian_eqOn_zero
    (i : ComplexFibreLineFrameChartIndex C σ O)
    {U : Set ℂ} (hU : IsOpen U)
    (hUtarget : U ⊆ (complexFibreLineFrameChart C σ hSmooth O i).target)
    {s Q : ℂ → ℂ} (hs : ContDiffOn ℝ ∞ s U)
    (hQ : AnalyticOnNhd ℂ Q U)
    (hsQ : EqOn (localDbar s)
      (fun z => star (Q z) /
        ((complexFibreCanonicalUnitMetric C σ hSmooth).weight i z : ℂ)) U) :
    EqOn (localEuclideanLaplacian
      (fun w => s w / complexFibreCanonicalUnitCoefficient C σ hSmooth i w))
      (fun _ => 0) U := by
  intro z hz
  exact complexFibreCanonicalUnitScalar_localEuclideanLaplacian_eq_zero
    C σ hSmooth i hU hUtarget hs hQ hsQ hz

end ArithCoh.Archimedean
