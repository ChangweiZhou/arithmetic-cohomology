module

public import RequestProject.Archimedean.ChartCutoffLogResidual
public import RequestProject.Archimedean.ChartWeightedDbarAdjointTest

/-!
# The actual cutoff residual divided by a smooth positive chart area density

The literal residual is bundled as a compact test, then multiplied using the
existing chart-smooth multiplier. Smoothness of the inverse density is proved
on the actual chart target. No global integral identity is assumed here.
-/

@[expose] public noncomputable section

open Complex Set TopologicalSpace
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

/-- The constructed residual, with its proved smoothness and physical chart support. -/
def chartCutoffLogResidualTest (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω) : 𝓓(Ω, ℂ) where
  toFun := chartCutoffLogResidual Ω a ha
  contDiff' := chartCutoffLogResidual_contDiff Ω a ha
  hasCompactSupport' := chartCutoffLogResidual_hasCompactSupport Ω a ha
  tsupport_subset' := chartCutoffLogResidual_tsupport_subset Ω a ha

@[simp] theorem chartCutoffLogResidualTest_apply (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω)
    (z : ℂ) : chartCutoffLogResidualTest Ω a ha z = chartCutoffLogResidual Ω a ha z := rfl

/-- Literal normalized residual divided by the actual positive chart density. -/
def chartCutoffLogAreaResidualTest (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω)
    (A : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hApos : ∀ z ∈ Ω, 0 < A z) : 𝓓(Ω, ℂ) :=
  chartSmoothMultiplierTest (fun z => (2 * (Real.pi : ℂ))⁻¹ * (A z : ℂ)⁻¹)
    (contDiffOn_const.mul ((Complex.ofRealCLM.contDiff.comp_contDiffOn hA).inv
      (fun z hz => Complex.ofReal_ne_zero.mpr (hApos z hz).ne')))
    (chartCutoffLogResidualTest Ω a ha)

@[simp] theorem chartCutoffLogAreaResidualTest_apply (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω)
    (A : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hApos : ∀ z ∈ Ω, 0 < A z) (z : ℂ) :
    chartCutoffLogAreaResidualTest Ω a ha A hA hApos z =
      ((2 * (Real.pi : ℂ))⁻¹ * (A z : ℂ)⁻¹) * chartCutoffLogResidual Ω a ha z := rfl

/-- Division by area does not enlarge the actual residual support. -/
theorem chartCutoffLogAreaResidualTest_tsupport_subset (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω)
    (A : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hApos : ∀ z ∈ Ω, 0 < A z) :
    tsupport (chartCutoffLogAreaResidualTest Ω a ha A hA hApos) ⊆
      tsupport (chartCutoffLogResidual Ω a ha) :=
  chartSmoothMultiplierTest_support _ _ _

/-- The area-divided residual still vanishes on a neighborhood of the actual pole. -/
theorem chartCutoffLogAreaResidualTest_notMem_tsupport_pole
    (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω)
    (A : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hApos : ∀ z ∈ Ω, 0 < A z) :
    a ∉ tsupport (chartCutoffLogAreaResidualTest Ω a ha A hA hApos) :=
  fun h => chartCutoffLogResidual_notMem_tsupport_pole Ω a ha
    (chartCutoffLogAreaResidualTest_tsupport_subset Ω a ha A hA hApos h)

/-- Density cancellation is literal everywhere, including off the chart support. -/
theorem chartCutoffLogAreaResidualTest_density_mul
    (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω)
    (A : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hApos : ∀ z ∈ Ω, 0 < A z) (z : ℂ) :
    (A z : ℂ) * chartCutoffLogAreaResidualTest Ω a ha A hA hApos z =
      (2 * (Real.pi : ℂ))⁻¹ * chartCutoffLogResidual Ω a ha z := by
  rw [chartCutoffLogAreaResidualTest_apply]
  by_cases hz : z ∈ Ω
  · have hn : (A z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hApos z hz).ne'
    calc
      _ = (2 * (Real.pi : ℂ))⁻¹ * ((A z : ℂ) * (A z : ℂ)⁻¹) *
          chartCutoffLogResidual Ω a ha z := by ring
      _ = _ := by rw [mul_inv_cancel₀ hn, mul_one]
  · have hr : chartCutoffLogResidual Ω a ha z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hs =>
        hz (chartCutoffLogResidual_tsupport_subset Ω a ha hs))
    simp only [hr, mul_zero]

end ArithCoh.Archimedean
