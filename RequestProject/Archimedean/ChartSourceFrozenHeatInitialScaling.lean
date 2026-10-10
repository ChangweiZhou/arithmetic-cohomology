module

public import RequestProject.Archimedean.ChartSourceFrozenHeatInitial
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The Haar change of variables attaches the rescaled dominated-convergence
theorem to the literal source-frozen kernel, including its exact plane density. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace ArithCoh.Archimedean

theorem chartFrozenHeatGaussian_scale (a ε : ℝ) (hε : ε ≠ 0) (z : ℂ) :
    ε ^ 2 * chartFrozenHeatGaussian a (ε ^ 2) (ε • z) =
      chartFrozenHeatGaussian a 1 z := by
  unfold chartFrozenHeatGaussian
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have he : -(a / ε ^ 2) * (ε ^ 2 * ‖z‖ ^ 2) = -a * ‖z‖ ^ 2 := by
    field_simp [hε]
  rw [he]
  simp only [div_one, mul_one]
  field_simp [hε, Real.pi_ne_zero]

theorem integral_chartSourceFrozenHeat_rescale (A : ℂ → ℝ) (f : ℂ → ℂ)
    (x : ℂ) {ε : ℝ} (hε : ε ≠ 0) :
    (∫ y : ℂ, (chartFrozenHeatGaussian (A y) (ε ^ 2) (x - y) : ℂ) * f y) =
      ∫ z : ℂ, (chartFrozenHeatGaussian (A (x + ε • z)) 1 z : ℂ) * f (x + ε • z) := by
  let F : ℂ → ℂ := fun y =>
    (chartFrozenHeatGaussian (A y) (ε ^ 2) (x - y) : ℂ) * f y
  have hs := Measure.integral_comp_smul (volume : Measure ℂ) (fun w => F (x + w)) ε
  rw [Complex.finrank_real_complex, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ε)),
    integral_add_left_eq_self] at hs
  have hscaled : (ε ^ 2) • (∫ z : ℂ, F (x + ε • z)) = ∫ y : ℂ, F y := by
    rw [hs, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hε), one_smul]
  rw [← hscaled, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [] with z
  dsimp only [F]
  have hn : x - (x + ε • z) = -(ε • z) := by abel
  rw [hn]
  change ((ε ^ 2 : ℝ) : ℂ) *
    ((chartFrozenHeatGaussian (A (x + ε • z)) (ε ^ 2) (-(ε • z)) : ℂ) *
      f (x + ε • z)) = _
  have hneg : chartFrozenHeatGaussian (A (x + ε • z)) (ε ^ 2) (-(ε • z)) =
      chartFrozenHeatGaussian (A (x + ε • z)) (ε ^ 2) (ε • z) := by
    simp only [chartFrozenHeatGaussian, norm_neg]
  rw [hneg, ← mul_assoc, ← Complex.ofReal_mul,
    chartFrozenHeatGaussian_scale _ ε hε z]

theorem tendsto_chartSourceFrozenHeat_initial
    {A : ℂ → ℝ} {f : ℂ → ℂ} {α β M : ℝ}
    (hα : 0 < α) (hM : 0 ≤ M)
    (hAlo : ∀ z, α ≤ A z) (hAhi : ∀ z, A z ≤ β)
    (hfbound : ∀ z, ‖f z‖ ≤ M) (hAmeas : Measurable A) (hfmeas : Measurable f)
    {x : ℂ} (hAx : ContinuousAt A x) (hfx : ContinuousAt f x) :
    Tendsto (fun ε : ℝ => ∫ y : ℂ,
      (chartFrozenHeatGaussian (A y) (ε ^ 2) (x - y) : ℂ) * f y)
      (𝓝[≠] 0) (𝓝 (f x)) := by
  have h : Tendsto (fun ε : ℝ => ∫ z : ℂ,
      (chartFrozenHeatGaussian (A (x + ε • z)) 1 z : ℂ) * f (x + ε • z))
      (𝓝[≠] 0) (𝓝 (f x)) :=
    (tendsto_chartSourceFrozenHeat_rescaled hα hM hAlo hAhi
      hfbound hAmeas hfmeas hAx hfx).mono_left nhdsWithin_le_nhds
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (integral_chartSourceFrozenHeat_rescale A f x hε).symm

theorem tendsto_chartSourceFrozenHeat_initial_time
    {A : ℂ → ℝ} {f : ℂ → ℂ} {α β M : ℝ}
    (hα : 0 < α) (hM : 0 ≤ M)
    (hAlo : ∀ z, α ≤ A z) (hAhi : ∀ z, A z ≤ β)
    (hfbound : ∀ z, ‖f z‖ ≤ M) (hAmeas : Measurable A) (hfmeas : Measurable f)
    {x : ℂ} (hAx : ContinuousAt A x) (hfx : ContinuousAt f x) :
    Tendsto (fun t : ℝ => ∫ y : ℂ,
      (chartFrozenHeatGaussian (A y) t (x - y) : ℂ) * f y)
      (𝓝[>] 0) (𝓝 (f x)) := by
  have hs : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (Real.sqrt_pos.mpr ht).ne'
  have h := (tendsto_chartSourceFrozenHeat_initial hα hM hAlo hAhi
    hfbound hAmeas hfmeas hAx hfx).comp hs
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp_apply, Real.sq_sqrt ht.le]

end ArithCoh.Archimedean
