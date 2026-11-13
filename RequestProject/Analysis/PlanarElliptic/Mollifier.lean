module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A radial mollifier on the plane

`radialBump t = smoothTransition (1 - ‖t‖²)` is a smooth radial bump supported in the unit disc,
and `mollifier ε t = (ε² I₀)⁻¹ radialBump (ε⁻¹ t)` (with `I₀ = ∫ radialBump`) is the associated
approximate identity. Unlike Mathlib's `ContDiffBump`, whose profile is chosen abstractly, this
mollifier is radial *by definition* (`mollifier_eq_profile`), which is what the mean value
argument for harmonic functions needs.

* `ae_tendsto_convolution_mollifier`: Lebesgue differentiation for this mollifier,
  `g ⋆ ρ_ε → g` almost everywhere as `ε → 0⁺`, for every locally integrable `g`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Real ContinuousLinearMap Module
open scoped Topology ContDiff Convolution

namespace ArithCoh.PlanarElliptic

/-- The radial profile `t ↦ smoothTransition (1 - ‖t‖²)`. -/
def radialBump (t : ℂ) : ℝ := smoothTransition (1 - ‖t‖ ^ 2)

/-- Its integral `I₀`. -/
def radialBumpIntegral : ℝ := ∫ t, radialBump t

/-- The mollifier at scale `ε`. -/
def mollifier (ε : ℝ) (t : ℂ) : ℝ := (ε ^ 2 * radialBumpIntegral)⁻¹ * radialBump (ε⁻¹ • t)

/-- The radial profile of the mollifier. -/
def mollifierProfile (ε r : ℝ) : ℝ :=
  (ε ^ 2 * radialBumpIntegral)⁻¹ * smoothTransition (1 - (ε⁻¹ * r) ^ 2)

theorem radialBump_contDiff : ContDiff ℝ ∞ radialBump :=
  smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

theorem radialBump_continuous : Continuous radialBump :=
  radialBump_contDiff.continuous

theorem radialBump_nonneg (t : ℂ) : 0 ≤ radialBump t := smoothTransition.nonneg _

theorem radialBump_le_one (t : ℂ) : radialBump t ≤ 1 := smoothTransition.le_one _

theorem radialBump_eq_zero {t : ℂ} (ht : 1 ≤ ‖t‖) : radialBump t = 0 := by
  apply smoothTransition.zero_of_nonpos
  nlinarith [norm_nonneg t]

theorem support_radialBump_subset : Function.support radialBump ⊆ ball (0 : ℂ) 1 := by
  intro t ht
  rw [mem_ball, dist_zero_right]
  by_contra h
  exact ht (radialBump_eq_zero (not_lt.mp h))

theorem hasCompactSupport_radialBump : HasCompactSupport radialBump :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) fun _ ht =>
    Function.notMem_support.mp fun h => ht (ball_subset_closedBall (support_radialBump_subset h))

theorem radialBump_zero : radialBump 0 = 1 := by
  simp [radialBump, smoothTransition.one]

theorem radialBumpIntegral_pos : 0 < radialBumpIntegral :=
  radialBump_continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    hasCompactSupport_radialBump radialBump_nonneg (by rw [radialBump_zero]; exact one_ne_zero)

section Scale

variable {ε : ℝ}

theorem mollifier_contDiff : ContDiff ℝ ∞ (mollifier ε) :=
  contDiff_const.mul (radialBump_contDiff.comp (contDiff_const_smul _))

theorem mollifier_continuous : Continuous (mollifier ε) := mollifier_contDiff.continuous

theorem norm_inv_smul (hε : 0 < ε) (t : ℂ) : ‖ε⁻¹ • t‖ = ε⁻¹ * ‖t‖ := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]

theorem mollifier_eq_profile (hε : 0 < ε) (t : ℂ) :
    mollifier ε t = mollifierProfile ε ‖t‖ := by
  simp only [mollifier, mollifierProfile, radialBump, norm_inv_smul hε]

theorem mollifier_nonneg (t : ℂ) : 0 ≤ mollifier ε t :=
  mul_nonneg (inv_nonneg.mpr (mul_nonneg (sq_nonneg ε) radialBumpIntegral_pos.le))
    (radialBump_nonneg _)

theorem mollifier_le (t : ℂ) :
    mollifier ε t ≤ (ε ^ 2 * radialBumpIntegral)⁻¹ := by
  have h0 : 0 ≤ (ε ^ 2 * radialBumpIntegral)⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (sq_nonneg ε) radialBumpIntegral_pos.le)
  calc mollifier ε t ≤ (ε ^ 2 * radialBumpIntegral)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (radialBump_le_one _) h0
    _ = _ := mul_one _

theorem mollifier_eq_zero (hε : 0 < ε) {t : ℂ} (ht : ε ≤ ‖t‖) : mollifier ε t = 0 := by
  rw [mollifier, radialBump_eq_zero, mul_zero]
  rw [norm_inv_smul hε]
  rw [le_inv_mul_iff₀ hε, mul_one]
  exact ht

theorem mollifierProfile_eq_zero (hε : 0 < ε) {r : ℝ} (hr : ε ≤ r) :
    mollifierProfile ε r = 0 := by
  have h1 : 1 ≤ ε⁻¹ * r := by rw [le_inv_mul_iff₀ hε, mul_one]; exact hr
  rw [mollifierProfile, smoothTransition.zero_of_nonpos, mul_zero]
  nlinarith

theorem mollifierProfile_continuous : Continuous (mollifierProfile ε) :=
  continuous_const.mul (smoothTransition.continuous.comp
    (continuous_const.sub ((continuous_const.mul continuous_id).pow 2)))

theorem support_mollifier_subset (hε : 0 < ε) :
    Function.support (mollifier ε) ⊆ ball (0 : ℂ) ε := by
  intro t ht
  rw [mem_ball, dist_zero_right]
  by_contra h
  exact ht (mollifier_eq_zero hε (not_lt.mp h))

theorem tsupport_mollifier_subset (hε : 0 < ε) :
    tsupport (mollifier ε) ⊆ closedBall (0 : ℂ) ε :=
  closure_minimal ((support_mollifier_subset hε).trans ball_subset_closedBall)
    isClosed_closedBall

theorem hasCompactSupport_mollifier (hε : 0 < ε) : HasCompactSupport (mollifier ε) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) ε)
    ((support_mollifier_subset hε).trans ball_subset_closedBall)

theorem mollifier_neg (t : ℂ) : mollifier ε (-t) = mollifier ε t := by
  simp [mollifier, radialBump, smul_neg, norm_neg]

theorem integral_mollifier (hε : 0 < ε) : ∫ t, mollifier ε t = 1 := by
  rw [show (fun t => mollifier ε t) =
      fun t => (ε ^ 2 * radialBumpIntegral)⁻¹ * radialBump (ε⁻¹ • t) from rfl,
    integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume radialBump hε.le,
    Complex.finrank_real_complex, smul_eq_mul]
  have := radialBumpIntegral_pos.ne'
  have h2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
  rw [radialBumpIntegral] at this ⊢
  field_simp

theorem integral_mollifier_sub (hε : 0 < ε) (x : ℂ) : ∫ t, mollifier ε (x - t) = 1 := by
  rw [integral_sub_left_eq_self (fun t => mollifier ε t), integral_mollifier hε]

end Scale

/-- **Lebesgue differentiation for the radial mollifier.** -/
theorem ae_tendsto_convolution_mollifier {g : ℂ → ℝ} (hg : LocallyIntegrable g) :
    ∀ᵐ x ∂volume, Tendsto (fun ε => (g ⋆[lsmul ℝ ℝ, volume] mollifier ε) x)
      (𝓝[>] 0) (𝓝 (g x)) := by
  filter_upwards [(Besicovitch.vitaliFamily (volume : Measure ℂ)).ae_tendsto_average_norm_sub hg]
    with x₀ h₀
  have hlim := h₀.comp (Besicovitch.tendsto_filterAt (volume : Measure ℂ) x₀)
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := eventually_mem_nhdsWithin
  have hV : 0 < (volume : Measure ℂ).real (ball 0 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hconv : (fun ε => (g ⋆[lsmul ℝ ℝ, volume] mollifier ε) x₀) =
      fun ε => ∫ y, mollifier ε (x₀ - y) • g y := by
    funext ε
    rw [convolution_def]
    congr 1
    funext y
    simp [smul_eq_mul, mul_comm]
  rw [hconv]
  apply tendsto_integral_smul_of_tendsto_average_norm_sub
    ((volume : Measure ℂ).real (ball 0 1) / radialBumpIntegral) hlim
  · exact Eventually.of_forall fun ε => hg.integrableOn_isCompact (isCompact_closedBall _ _)
  · apply tendsto_const_nhds.congr'
    filter_upwards [hpos] with ε hε
    exact (integral_mollifier_sub hε x₀).symm
  · filter_upwards [hpos] with ε hε
    intro y hy
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    by_contra h
    exact hy (mollifier_eq_zero hε (not_le.mp h).le)
  · filter_upwards [hpos] with ε hε
    intro y
    rw [abs_of_nonneg (mollifier_nonneg _), Measure.addHaar_real_closedBall _ _ hε.le,
      Complex.finrank_real_complex]
    refine (mollifier_le _).trans (le_of_eq ?_)
    have := radialBumpIntegral_pos.ne'
    have h2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
    field_simp

end ArithCoh.PlanarElliptic
