module

public import RequestProject.Analysis.PlanarElliptic.Mollifier
public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Radial integrals and the mean value property against the mollifier

* `integral_mul_radial_eq_zero`: if `F` has vanishing integral on every circle `|s| = r` with
  `0 < r < δ`, then `∫ F(s) G(|s|) ds = 0` for every continuous profile `G` vanishing on `[δ, ∞)`.
  (Polar coordinates + Fubini.)
* `convolution_mollifier_eq_of_harmonic`: if `H` is continuous and harmonic near `closedBall x δ`,
  then `(H ⋆ ρ_δ)(x) = H(x)`. This is the mean value property (`HarmonicOnNhd.circleAverage_eq`)
  integrated against the radial mollifier.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Real ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff Convolution

namespace ArithCoh.PlanarElliptic

theorem polarCoord_symm_eq_circleMap (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
  rw [Complex.polarCoord_symm_apply, circleMap, zero_add, Complex.exp_mul_I]
  push_cast
  ring

theorem continuous_circleMap_zero_prod :
    Continuous fun p : ℝ × ℝ => circleMap 0 p.1 p.2 := by
  unfold circleMap
  fun_prop

/-- **Radial integrals in polar coordinates.** -/
theorem integral_mul_radial_eq_zero {F : ℂ → ℝ} (hF : Continuous F) {G : ℝ → ℝ}
    (hG : Continuous G) {δ : ℝ} (hGδ : ∀ r, δ ≤ r → G r = 0)
    (hcirc : ∀ r, 0 < r → r < δ → ∫ θ in (-π)..π, F (circleMap 0 r θ) = 0) :
    ∫ s, F s * G ‖s‖ = 0 := by
  rw [← Complex.integral_comp_polarCoord_symm]
  set H : ℝ × ℝ → ℝ := fun p => p.1 * (F (circleMap 0 p.1 p.2) * G p.1) with hHdef
  have hEq : EqOn (fun p : ℝ × ℝ => p.1 • (F (Complex.polarCoord.symm p) *
      G ‖Complex.polarCoord.symm p‖)) H polarCoord.target := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    simp only [hHdef, smul_eq_mul, polarCoord_symm_eq_circleMap, norm_circleMap_zero,
      abs_of_pos hp1]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hEq, polarCoord_target]
  have hHc : Continuous H := by
    simp only [hHdef]
    exact continuous_fst.mul ((hF.comp continuous_circleMap_zero_prod).mul
      (hG.comp continuous_fst))
  have hint : IntegrableOn H (Ioi 0 ×ˢ Ioo (-π) π) := by
    have hK : IntegrableOn H (Icc 0 δ ×ˢ Icc (-π) π) :=
      hHc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    refine hK.of_forall_diff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    rintro ⟨r, θ⟩ ⟨⟨hr, hθ⟩, hn⟩
    have hr' : δ ≤ r := by
      by_contra h
      exact hn ⟨⟨le_of_lt hr, (not_le.mp h).le⟩, ⟨hθ.1.le, hθ.2.le⟩⟩
    simp only [hHdef, hGδ r hr', mul_zero]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod H
    (by rw [Measure.prod_restrict]; exact hint)]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro r hr
  have hr : 0 < r := hr
  simp only [hHdef]
  have : (fun θ : ℝ => r * (F (circleMap 0 r θ) * G r)) =
      fun θ => (r * G r) * F (circleMap 0 r θ) := by
    funext θ; ring
  rw [this, integral_const_mul]
  rcases lt_or_ge r δ with hrδ | hrδ
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
      (by linarith [pi_pos]), hcirc r hr hrδ, mul_zero]
  · rw [hGδ r hrδ, mul_zero, zero_mul]

/-- The integral over `[-π, π]` of a function on a circle is `2π` times its circle average. -/
theorem integral_circleMap_neg_pi_pi {H : ℂ → ℝ} (x : ℂ) (r : ℝ) :
    ∫ θ in (-π)..π, H (circleMap x r θ) = 2 * π * circleAverage H x r := by
  have hper : Function.Periodic (fun θ => H (circleMap x r θ)) (2 * π) :=
    fun θ => by simp [periodic_circleMap x r θ]
  have h := hper.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at h
  rw [h, circleAverage_def, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- **Mean value property against the radial mollifier.** -/
theorem convolution_mollifier_eq_of_harmonic {H : ℂ → ℝ} (hHc : Continuous H) {x : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hH : HarmonicOnNhd H (closedBall x δ)) :
    (H ⋆[lsmul ℝ ℝ, volume] mollifier δ) x = H x := by
  have hρc : HasCompactSupport (mollifier δ) := hasCompactSupport_mollifier hδ
  have h1 : (H ⋆[lsmul ℝ ℝ, volume] mollifier δ) x = ∫ t, H (x + t) * mollifier δ t := by
    rw [convolution_eq_swap]
    simp only [lsmul_apply, smul_eq_mul]
    rw [← integral_neg_eq_self (fun t => H (x + t) * mollifier δ t)]
    simp only [mollifier_neg, ← sub_eq_add_neg]
  have hI1 : Integrable (fun t => H (x + t) * mollifier δ t) :=
    ((hHc.comp (continuous_const.add continuous_id)).mul mollifier_continuous).integrable_of_hasCompactSupport
      hρc.mul_left
  have hI2 : Integrable (fun t => H x * mollifier δ t) :=
    (continuous_const.mul mollifier_continuous).integrable_of_hasCompactSupport hρc.mul_left
  have h2 : ∫ t, (H (x + t) - H x) * mollifier δ t = 0 := by
    have hrad : (fun t => (H (x + t) - H x) * mollifier δ t) =
        fun t => (H (x + t) - H x) * mollifierProfile δ ‖t‖ := by
      funext t; rw [mollifier_eq_profile hδ]
    rw [hrad]
    refine integral_mul_radial_eq_zero ((hHc.comp (continuous_const.add continuous_id)).sub
      continuous_const) mollifierProfile_continuous (fun r hr => mollifierProfile_eq_zero hδ hr) ?_
    intro r hr hrδ
    have hcm : ∀ θ, x + circleMap 0 r θ = circleMap x r θ := fun θ => by simp [circleMap]
    show ∫ θ in (-π)..π, (H (x + circleMap 0 r θ) - H x) = 0
    simp only [hcm]
    rw [intervalIntegral.integral_sub, integral_circleMap_neg_pi_pi,
      HarmonicOnNhd.circleAverage_eq (HarmonicOnNhd.mono hH (closedBall_subset_closedBall
        (show |r| ≤ δ by rw [abs_of_pos hr]; exact hrδ.le))),
      intervalIntegral.integral_const, smul_eq_mul]
    · ring
    · exact (hHc.comp (continuous_circleMap x r)).intervalIntegrable _ _
    · exact intervalIntegrable_const
  have h3 : ∫ t, (H (x + t) - H x) * mollifier δ t =
      (∫ t, H (x + t) * mollifier δ t) - ∫ t, H x * mollifier δ t := by
    calc ∫ t, (H (x + t) - H x) * mollifier δ t
        = ∫ t, (H (x + t) * mollifier δ t - H x * mollifier δ t) := by
          congr 1; funext t; ring
      _ = _ := integral_sub hI1 hI2
  have h4 := h3.symm.trans h2
  rw [integral_const_mul, integral_mollifier hδ, mul_one] at h4
  rw [h1]
  exact sub_eq_zero.mp h4

end ArithCoh.PlanarElliptic
