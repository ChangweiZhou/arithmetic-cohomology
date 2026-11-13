module

public import RequestProject.Archimedean.ChartCutoffLogResidual

/-!
# Reality of the literal cutoff logarithmic potential and residual

The cutoff is the complexification of the constructed real compact test.
Conjugation commutes with its actual real directional derivatives, so both
its Hessian trace and the literal logarithmic residual are real-valued.
-/

@[expose] public noncomputable section

open Complex Set TopologicalSpace
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

/-- Actual real directional differentiation preserves conjugation-fixed tests. -/
theorem chartLog_directional_conj_fixed {Ω : Opens ℂ} (χ : 𝓓(Ω, ℂ))
    (hχ : chartConj Ω χ = χ) (v : ℂ) :
    chartConj Ω (chartDirectional Ω v χ) = chartDirectional Ω v χ := by
  apply TestFunction.ext
  intro z
  change star (fderiv ℝ χ z v) = fderiv ℝ χ z v
  have h := chartConj_fderiv χ z v
  rw [hχ] at h
  exact h.symm

/-- The actual chart Hessian trace preserves conjugation-fixed tests. -/
theorem chartLog_laplacian_conj_fixed {Ω : Opens ℂ} (χ : 𝓓(Ω, ℂ))
    (hχ : chartConj Ω χ = χ) :
    chartConj Ω (chartLaplacian Ω χ) = chartLaplacian Ω χ := by
  have hx := chartLog_directional_conj_fixed (chartDirectional Ω 1 χ)
    (chartLog_directional_conj_fixed χ hχ 1) 1
  have hy := chartLog_directional_conj_fixed (chartDirectional Ω I χ)
    (chartLog_directional_conj_fixed χ hχ I) I
  change chartConj Ω (chartDirectional Ω 1 (chartDirectional Ω 1 χ) +
    chartDirectional Ω I (chartDirectional Ω I χ)) =
      chartDirectional Ω 1 (chartDirectional Ω 1 χ) +
        chartDirectional Ω I (chartDirectional Ω I χ)
  rw [map_add, hx, hy]

/-- The chosen cutoff is literally the complexification of a real compact test. -/
theorem chartLogCutoff_conj_fixed (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω) :
    chartConj Ω (chartLogCutoff Ω a ha) = chartLogCutoff Ω a ha := by
  apply TestFunction.ext
  intro z
  change star (chartCompactTargetCutoff Ω {a} isCompact_singleton
    (singleton_subset_iff.mpr ha) z : ℂ) =
      (chartCompactTargetCutoff Ω {a} isCompact_singleton
        (singleton_subset_iff.mpr ha) z : ℂ)
  exact Complex.conj_ofReal _

/-- The explicit residual, including its value at the pole, is conjugation-fixed. -/
theorem chartCutoffLogResidual_star (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω) (z : ℂ) :
    star (chartCutoffLogResidual Ω a ha z) = chartCutoffLogResidual Ω a ha z := by
  let χ := chartLogCutoff Ω a ha
  have hχ := chartLogCutoff_conj_fixed Ω a ha
  have hx := congrArg (fun t : 𝓓(Ω, ℂ) => t z)
    (chartLog_directional_conj_fixed χ hχ 1)
  have hy := congrArg (fun t : 𝓓(Ω, ℂ) => t z)
    (chartLog_directional_conj_fixed χ hχ I)
  have hΔ := congrArg (fun t : 𝓓(Ω, ℂ) => t z)
    (chartLog_laplacian_conj_fixed χ hχ)
  change star (chartDirectional Ω 1 χ z) = chartDirectional Ω 1 χ z at hx
  change star (chartDirectional Ω I χ z) = chartDirectional Ω I χ z at hy
  change star (chartLaplacian Ω χ z) = chartLaplacian Ω χ z at hΔ
  change star (chartLogResidual χ a z) = chartLogResidual χ a z
  simp only [chartLogResidual, star_add, star_mul, star_sub, star_ofNat, hx, hy, hΔ,
    chartLogNormAt, chartLogNorm, Complex.star_def, Complex.conj_ofReal]
  ring

/-- The actual smooth compact residual has zero imaginary part. -/
theorem chartCutoffLogResidual_im (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω) (z : ℂ) :
    (chartCutoffLogResidual Ω a ha z).im = 0 :=
  Complex.conj_eq_iff_im.mp (chartCutoffLogResidual_star Ω a ha z)

/-- A literal real representative of the residual is its real part. -/
theorem chartCutoffLogResidual_eq_ofReal_re (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω) (z : ℂ) :
    chartCutoffLogResidual Ω a ha z = ((chartCutoffLogResidual Ω a ha z).re : ℂ) :=
  (Complex.conj_eq_iff_re.mp (chartCutoffLogResidual_star Ω a ha z)).symm

/-- The compact negative-logarithm potential is real at every point. -/
theorem chartCutoffNegLogPotential_star (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω) (z : ℂ) :
    star (chartCutoffNegLogPotential Ω a ha z) = chartCutoffNegLogPotential Ω a ha z := by
  have hχ := congrArg (fun t : 𝓓(Ω, ℂ) => t z) (chartLogCutoff_conj_fixed Ω a ha)
  change star (chartLogCutoff Ω a ha z) = chartLogCutoff Ω a ha z at hχ
  simp only [chartCutoffNegLogPotential, star_neg, star_mul, hχ,
    chartLogNormAt, chartLogNorm, Complex.star_def, Complex.conj_ofReal]
  ring

theorem chartCutoffNegLogPotential_im (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω) (z : ℂ) :
    (chartCutoffNegLogPotential Ω a ha z).im = 0 :=
  Complex.conj_eq_iff_im.mp (chartCutoffNegLogPotential_star Ω a ha z)

end ArithCoh.Archimedean
