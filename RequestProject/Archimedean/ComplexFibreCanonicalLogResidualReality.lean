module

public import RequestProject.Archimedean.ComplexFibreCanonicalLogAreaResidual
public import RequestProject.Archimedean.ChartCutoffLogReality

/-! The constructed normalized chart residual and its original global scalar
extension are real-valued. This uses their literal coefficients and actual
support, rather than an assumed preservation-of-reality property. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Set TopologicalSpace
open ArithCoh.Curves
open scoped Topology ContDiff Distributions

namespace ArithCoh.Archimedean

/-- Real area division preserves reality of the literal chart residual. -/
theorem chartCutoffLogAreaResidualTest_star (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω)
    (A : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hApos : ∀ z ∈ Ω, 0 < A z) (z : ℂ) :
    star (chartCutoffLogAreaResidualTest Ω a ha A hA hApos z) =
      chartCutoffLogAreaResidualTest Ω a ha A hA hApos z := by
  have hr : (starRingEnd ℂ) (chartCutoffLogResidual Ω a ha z) =
      chartCutoffLogResidual Ω a ha z := chartCutoffLogResidual_star Ω a ha z
  simp only [chartCutoffLogAreaResidualTest_apply, Complex.star_def, map_mul, map_inv₀,
    Complex.conj_ofNat, Complex.conj_ofReal, hr]

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance canonicalLogResidualRealityPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (A : ComplexFibreSmoothAreaDensity C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf)) (q : ComplexRationalPoint C σ)

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "i" => complexFibreCanonicalUnitFrameChart C σ q
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O i
local notation "Ω" => complexFibreLineFrameTarget C σ hSmooth O i

/-- Reality holds on the unchanged original point carrier, including off the chart. -/
theorem complexFibreCanonicalLogAreaResidual_star (p : ComplexRationalPoint C σ) :
    star ((complexFibreCanonicalLogAreaResidual C σ hSmooth A q).val p) =
      (complexFibreCanonicalLogAreaResidual C σ hSmooth A q).val p := by
  by_cases hp : p ∈ (φ).source
  · have he : (complexFibreCanonicalLogAreaResidual C σ hSmooth A q).val p =
        complexFibreCanonicalLogAreaResidualTest C σ hSmooth A q ((φ) p) := by
      change (complexFibreCanonicalScalarChartTest C σ hSmooth q
        (complexFibreCanonicalLogAreaResidualTest C σ hSmooth A q)).val p = _
      simpa only [(φ).left_inv hp] using
        complexFibreCanonicalScalarChartTest_in_chart C σ hSmooth q
          (complexFibreCanonicalLogAreaResidualTest C σ hSmooth A q) ((φ) p)
          ((φ).map_source hp)
    rw [he]
    exact chartCutoffLogAreaResidualTest_star Ω ((φ) q)
      (complexFibreCanonicalLogPole_mem_target C σ hSmooth q)
      (A.weight i) (A.smooth i) (A.positive i) ((φ) p)
  · have hz : (complexFibreCanonicalLogAreaResidual C σ hSmooth A q).val p = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hs => hp
        (complexFibreCanonicalLogAreaResidual_tsupport_subset_source C σ hSmooth A q hs))
    rw [hz, star_zero]

/-- The original residual has zero imaginary part at every original point. -/
theorem complexFibreCanonicalLogAreaResidual_im (p : ComplexRationalPoint C σ) :
    ((complexFibreCanonicalLogAreaResidual C σ hSmooth A q).val p).im = 0 :=
  Complex.conj_eq_iff_im.mp (complexFibreCanonicalLogAreaResidual_star C σ hSmooth A q p)

/-- Its real part is a literal real representative of the original smooth scalar. -/
theorem complexFibreCanonicalLogAreaResidual_eq_ofReal_re (p : ComplexRationalPoint C σ) :
    (complexFibreCanonicalLogAreaResidual C σ hSmooth A q).val p =
      (((complexFibreCanonicalLogAreaResidual C σ hSmooth A q).val p).re : ℂ) :=
  (Complex.conj_eq_iff_re.mp
    (complexFibreCanonicalLogAreaResidual_star C σ hSmooth A q p)).symm

end ArithCoh.Archimedean
