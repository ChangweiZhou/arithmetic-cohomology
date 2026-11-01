module
public import RequestProject.Jorgenson.Degeneration.SpinRadialResidualKernel
public import RequestProject.Archimedean.HeatKernelResidualSeriesEquation

/-! # Produced local Volterra envelope for the actual spin residual kernel -/
@[expose] public noncomputable section
open MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin
open ArithCoh.Archimedean

def spinRadialResidualConstant (ℓ k : ℝ) : ℝ := radialPotentialBound ℓ k + 1

theorem spinRadialResidualConstant_pos (ℓ k : ℝ) : 0 < spinRadialResidualConstant ℓ k := by
  have hh := radialPotentialBound_nonneg ℓ k
  dsimp [spinRadialResidualConstant]
  linarith

theorem spinRadialResidual_profile_ge (ℓ k : ℝ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    radialPotentialBound ℓ k ≤ spinRadialResidualConstant ℓ k / Real.sqrt t := by
  have hs : Real.sqrt t ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht1
  apply (le_div_iff₀ (Real.sqrt_pos.mpr ht)).mpr
  have hh := mul_le_mul_of_nonneg_left hs (radialPotentialBound_nonneg ℓ k)
  dsimp [spinRadialResidualConstant]
  linarith

theorem spinRadialResidual_envelope (ℓ k : ℝ) (hℓ : ℓ ≠ 0) :
    MeasureHeatKernelEnvelope (volume : Measure ℝ) (spinRadialResidualKernel ℓ k)
      (heatResidualProfile (spinRadialResidualConstant ℓ k) 0) 1 := by
  refine ⟨spinRadialResidualKernel_measurable ℓ k hℓ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht _
    exact heatResidualProfile_nonneg (spinRadialResidualConstant_pos ℓ k).le 0 t
  · intro t _ _ x
    exact spinRadialResidualKernel_row_integrable ℓ k t x
  · intro t _ _ y
    exact spinRadialResidualKernel_column_integrable ℓ k hℓ t y
  · intro t ht ht1 x
    simpa only [heatResidualProfile, pow_zero, mul_one] using
      (spinRadialResidualKernel_row_mass ℓ k hℓ ht x).trans (spinRadialResidual_profile_ge ℓ k ht ht1)
  · intro t ht ht1 y
    simpa only [heatResidualProfile, pow_zero, mul_one] using
      (spinRadialResidualKernel_column_mass ℓ k hℓ ht y).trans (spinRadialResidual_profile_ge ℓ k ht ht1)
  · intro t ht ht1 x y
    simp only [heatResidualProfile, pow_zero, mul_one]
    apply (spinRadialResidualKernel_sup ℓ k hℓ ht x y).trans
    apply (le_div_iff₀ ht).mpr
    calc
      _ ≤ radialPotentialBound ℓ k / Real.sqrt t := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left ht1
          (div_nonneg (radialPotentialBound_nonneg ℓ k) (Real.sqrt_nonneg t))
      _ ≤ _ := (div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr ht)).mpr (by
        dsimp [spinRadialResidualConstant]
        linarith)

def spinRadialResidualTime (ℓ k : ℝ) : ℝ :=
  min 1 ((1 / (4 * Real.pi * spinRadialResidualConstant ℓ k)) ^ 2)

theorem spinRadialResidualTime_pos (ℓ k : ℝ) : 0 < spinRadialResidualTime ℓ k := by
  have hh := spinRadialResidualConstant_pos ℓ k
  dsimp [spinRadialResidualTime]
  positivity

theorem spinRadialResidual_half (ℓ k : ℝ) {t : ℝ} (hT : t ≤ spinRadialResidualTime ℓ k) :
    2 * Real.pi * spinRadialResidualConstant ℓ k * Real.sqrt t ≤ 1 / 2 := by
  have hC := spinRadialResidualConstant_pos ℓ k
  have hi : 0 < 1 / (4 * Real.pi * spinRadialResidualConstant ℓ k) := by positivity
  have hs := Real.sqrt_le_sqrt (hT.trans (min_le_right 1
    ((1 / (4 * Real.pi * spinRadialResidualConstant ℓ k)) ^ 2)))
  rw [Real.sqrt_sq_eq_abs, abs_of_pos hi] at hs
  have hm := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 2 * Real.pi * spinRadialResidualConstant ℓ k by positivity)
  have he : 2 * Real.pi * spinRadialResidualConstant ℓ k *
      (1 / (4 * Real.pi * spinRadialResidualConstant ℓ k)) = 1 / 2 := by
    field_simp; ring
  rwa [he] at hm


theorem spinRadialResidual_small (ℓ k : ℝ) {t : ℝ} (hT : t ≤ spinRadialResidualTime ℓ k) :
    2 * Real.pi * spinRadialResidualConstant ℓ k * Real.sqrt t < 1 :=
  lt_of_le_of_lt (spinRadialResidual_half ℓ k hT) (by norm_num)

/-- The original free Gaussian also satisfies the shared constant-mass envelope,
with every entry supplied from its actual density and mass formulas. -/
theorem spinRadialFreeGaussian_envelope :
    MeasureHeatKernelEnvelope (volume : Measure ℝ)
      (fun t x y => (radialGaussianKernel t x y : ℂ)) (fun _ => 1) 1 := by
  refine ⟨Complex.continuous_ofReal.measurable.comp radialGaussianKernel_spaceTime_measurable,
    fun _ _ _ => zero_le_one, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _ _ x
    exact (radialGaussianKernel_row_integrable t x).ofReal
  · intro t _ _ y
    exact (radialGaussianKernel_column_integrable t y).ofReal
  · intro t ht _ x
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (radialGaussianKernel_nonneg t x _)] using
      (radialGaussianKernel_row_mass ht x).le
  · intro t ht _ y
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (radialGaussianKernel_nonneg t _ y)] using
      (radialGaussianKernel_column_mass ht y).le
  · intro t ht ht1 x y
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (radialGaussianKernel_nonneg t x y), one_div]
    apply (radialGaussianKernel_le_inv_sqrt ht x y).trans
    have hs : Real.sqrt t ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht1
    have htS : t ≤ Real.sqrt t := by nlinarith [Real.sq_sqrt ht.le, Real.sqrt_nonneg t]
    exact (inv_le_inv₀ (Real.sqrt_pos.mpr ht) ht).mpr htS

end ArithCoh.Jorgenson.Degeneration.Spin
