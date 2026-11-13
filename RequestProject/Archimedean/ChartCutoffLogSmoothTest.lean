module

public import RequestProject.Archimedean.ChartCutoffLogParametrix
public import RequestProject.Archimedean.ChartWeightedDbarAdjointTest

/-!
# Localizing an actual smooth chart function for the logarithmic weak identity

A compact test inside the original open chart is constructed equal to the
supplied smooth chart function on a neighbourhood of the full logarithmic
cutoff support. Equality of actual first and second derivatives follows from
that neighbourhood equality, before the compact-test point-charge identity
is applied. Both local products in the resulting identity are genuinely L1.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Set Filter TopologicalSpace
open scoped Topology ContDiff Distributions

namespace ArithCoh.Archimedean

/-- A compact original-chart test that agrees with f near the full cutoff support. -/
def chartLogLocalizedTest (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω)
    (f : ℂ → ℂ) (hf : ContDiffOn ℝ ∞ f Ω) : 𝓓(Ω, ℂ) :=
  chartSmoothMultiplierTest f hf
    (TestFunction.postcompCLM Complex.ofRealCLM
      (chartCompactTargetCutoff Ω (tsupport (chartLogCutoff Ω a ha))
        (chartLogCutoff Ω a ha).hasCompactSupport (chartLogCutoff Ω a ha).tsupport_subset))

/-- The localization is equality of germs, not merely equality of values. -/
theorem chartLogLocalizedTest_eventuallyEq (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω)
    (f : ℂ → ℂ) (hf : ContDiffOn ℝ ∞ f Ω) {z : ℂ}
    (hz : z ∈ tsupport (chartLogCutoff Ω a ha)) :
    (chartLogLocalizedTest Ω a ha f hf : ℂ → ℂ) =ᶠ[𝓝 z] f := by
  have h := (chartCompactTargetCutoff_eq_one_nhds Ω (tsupport (chartLogCutoff Ω a ha))
    (chartLogCutoff Ω a ha).hasCompactSupport (chartLogCutoff Ω a ha).tsupport_subset).filter_mono
      (nhds_le_nhdsSet hz)
  filter_upwards [h] with w hw
  change f w * (chartCompactTargetCutoff Ω (tsupport (chartLogCutoff Ω a ha))
    (chartLogCutoff Ω a ha).hasCompactSupport (chartLogCutoff Ω a ha).tsupport_subset w : ℂ) = f w
  rw [hw, Complex.ofReal_one, mul_one]

/-- Both actual derivatives agree on the support, by differentiating the
proved germ equality. No pointwise substitution under a derivative is used. -/
theorem chartLogLocalizedTest_derivatives (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω)
    (f : ℂ → ℂ) (hf : ContDiffOn ℝ ∞ f Ω) {z : ℂ}
    (hz : z ∈ tsupport (chartLogCutoff Ω a ha)) :
    fderiv ℝ (chartLogLocalizedTest Ω a ha f hf : ℂ → ℂ) z = fderiv ℝ f z ∧
      fderiv ℝ (fderiv ℝ (chartLogLocalizedTest Ω a ha f hf : ℂ → ℂ)) z =
        fderiv ℝ (fderiv ℝ f) z := by
  have h := chartLogLocalizedTest_eventuallyEq Ω a ha f hf hz
  exact ⟨h.fderiv_eq (𝕜 := ℝ), (h.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)⟩

/-- The existing test Laplacian equals the actual Hessian trace of the original
chart function wherever its logarithmic cutoff can contribute. -/
theorem chartLogLocalizedTest_laplacian_eq (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω)
    (f : ℂ → ℂ) (hf : ContDiffOn ℝ ∞ f Ω) {z : ℂ}
    (hz : z ∈ tsupport (chartLogCutoff Ω a ha)) :
    chartLaplacian Ω (chartLogLocalizedTest Ω a ha f hf) z = localEuclideanLaplacian f z := by
  rw [chartLog_chartLaplacian_eq_localEuclideanLaplacian]
  unfold localEuclideanLaplacian
  rw [(chartLogLocalizedTest_derivatives Ω a ha f hf hz).2]

/-- The genuine flat cutoff-potential weak identity extends to any function
smooth on the original chart. Both local integrands are proved integrable. -/
theorem chartCutoffNegLogPotential_flat_smooth_identity
    (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω)
    (f : ℂ → ℂ) (hf : ContDiffOn ℝ ∞ f Ω) :
    Integrable (fun z => chartCutoffNegLogPotential Ω a ha z *
      (-(2 * (Real.pi : ℂ))⁻¹ * localEuclideanLaplacian f z)) volume ∧
    Integrable (fun z => chartCutoffLogResidual Ω a ha z * f z) volume ∧
    (∫ z, chartCutoffNegLogPotential Ω a ha z *
      (-(2 * (Real.pi : ℂ))⁻¹ * localEuclideanLaplacian f z)) =
      f a + (2 * (Real.pi : ℂ))⁻¹ * (∫ z, chartCutoffLogResidual Ω a ha z * f z) := by
  let χ := chartLogCutoff Ω a ha
  let ψ := chartLogLocalizedTest Ω a ha f hf
  let c : ℂ := (2 * (Real.pi : ℂ))⁻¹
  have hleft : (fun z => chartCutoffNegLogPotential Ω a ha z *
        (-c * localEuclideanLaplacian f z)) =
      (fun z => chartCutoffNegLogPotential Ω a ha z * (-c * chartLaplacian Ω ψ z)) := by
    funext z
    by_cases hz : z ∈ tsupport χ
    · rw [chartLogLocalizedTest_laplacian_eq Ω a ha f hf hz]
    · have hpot : chartCutoffNegLogPotential Ω a ha z = 0 := by
        change -(χ z * chartLogNormAt a z) = 0
        rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, neg_zero]
      simp only [hpot, zero_mul]
  have hres : (fun z => chartCutoffLogResidual Ω a ha z * f z) =
      (fun z => chartCutoffLogResidual Ω a ha z * ψ z) := by
    funext z
    by_cases hz : z ∈ tsupport χ
    · rw [(chartLogLocalizedTest_eventuallyEq Ω a ha f hf hz).self_of_nhds]
    · have hR : chartCutoffLogResidual Ω a ha z = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hz (chartLogResidual_tsupport_subset χ a h))
      simp only [hR, zero_mul]
  have hcompact : Integrable (fun z => chartCutoffNegLogPotential Ω a ha z *
      (-c * chartLaplacian Ω ψ z)) volume := by
    have hi := chartLogNormAt_test_integrable a (chartLogTestProduct χ (chartLaplacian Ω ψ))
    apply (hi.const_mul c).congr
    exact Eventually.of_forall (fun z => by
      simp only [chartLogTestProduct_apply, chartCutoffNegLogPotential]
      change c * (chartLogNormAt a z * (χ z * chartLaplacian Ω ψ z)) =
        -(χ z * chartLogNormAt a z) * (-c * chartLaplacian Ω ψ z)
      ring)
  have hrescompact : Integrable (fun z => chartCutoffLogResidual Ω a ha z * ψ z) volume :=
    ((chartCutoffLogResidual_contDiff Ω a ha).mul ψ.contDiff).continuous.integrable_of_hasCompactSupport
      (chartCutoffLogResidual_hasCompactSupport Ω a ha).mul_right
  have haS : a ∈ tsupport χ := by
    apply subset_tsupport χ
    change χ a ≠ 0
    rw [(chartLogCutoff_eventuallyEq_one Ω a ha).self_of_nhds]
    exact one_ne_zero
  have hψa : ψ a = f a :=
    (chartLogLocalizedTest_eventuallyEq Ω a ha f hf haS).self_of_nhds
  refine ⟨?_, ?_, ?_⟩
  · change Integrable (fun z => chartCutoffNegLogPotential Ω a ha z *
      (-c * localEuclideanLaplacian f z)) volume
    rw [hleft]
    exact hcompact
  · rw [hres]
    exact hrescompact
  · change (∫ z, chartCutoffNegLogPotential Ω a ha z * (-c * localEuclideanLaplacian f z)) =
      f a + c * (∫ z, chartCutoffLogResidual Ω a ha z * f z)
    rw [hleft, hres, ← hψa]
    exact chartCutoffNegLogPotential_flat_test_identity Ω a ha ψ

end ArithCoh.Archimedean
