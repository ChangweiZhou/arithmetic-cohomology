module
public import RequestProject.Jorgenson.Degeneration.SpinRadialCorrectedKernel

/-! # The actual corrected integral operator and its produced strong initial value -/
@[expose] public noncomputable section
open MeasureTheory Filter Topology
namespace ArithCoh.Jorgenson.Degeneration.Spin
open ArithCoh.Archimedean

theorem spinRadialCorrectedOperator_ae (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ) (ht : 0 < t)
    (hT : t ≤ spinRadialResidualTime ℓ k) (u : RadialL2) :
    (spinRadialCorrectedOperator ℓ k hℓ t ht hT u : ℝ → ℂ) =ᵐ[volume]
      fun x => ∫ y, spinRadialCorrectedKernel ℓ k t x y * u y := by
  let S := spinRadialCorrectionSchur ℓ k hℓ t ht hT
  filter_upwards [radialGaussianOperator_ae t ht u, S.coeFn_toL2 u,
    Lp.coeFn_sub (radialGaussianOperator t ht u) (S.operator u),
    (radialGaussianSchur t ht).kernel_apply_integrable u, S.kernel_apply_integrable u]
    with x h1 h2 h3 hi1 hi2
  change (radialGaussianOperator t ht u - S.operator u) x = _
  change S.operator u x = _ at h2
  change Integrable (fun y => (radialGaussianKernel t x y : ℂ) * u y) at hi1
  rw [h3, Pi.sub_apply, h1, h2, ← integral_sub hi1 hi2]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    simp only [spinRadialCorrectedKernel, measureHeatCorrectedKernel, S,
      spinRadialCorrectionSchur, measureHeatParametrixSchurKernel,
      measureHeatParametrixTail, Nat.add_zero, sub_mul]

theorem spinRadialCorrectedOperator_error_norm (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ) (ht : 0 < t)
    (hT : t ≤ spinRadialResidualTime ℓ k) :
    ‖spinRadialCorrectedOperator ℓ k hℓ t ht hT - radialGaussianOperator t ht‖ ≤
      4 * spinRadialResidualConstant ℓ k * Real.sqrt t := by
  have he : spinRadialCorrectedOperator ℓ k hℓ t ht hT - radialGaussianOperator t ht =
      -(spinRadialCorrectionSchur ℓ k hℓ t ht hT).operator := by
    unfold spinRadialCorrectedOperator
    abel
  rw [he, norm_neg]
  exact spinRadialCorrectionOperator_norm ℓ k hℓ t ht hT

/-- Extend the local family by the free evolution outside its convergence
interval solely to state its actual strong initial value. -/
def spinRadialCorrectedEvolution (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ) : RadialL2 →L[ℂ] RadialL2 :=
  if h : 0 < t ∧ t ≤ spinRadialResidualTime ℓ k then
    spinRadialCorrectedOperator ℓ k hℓ t h.1 h.2 else radialGaussianEvolution t

theorem spinRadialCorrectedEvolution_error (ℓ k : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 < t) :
    ‖spinRadialCorrectedEvolution ℓ k hℓ t - radialGaussianEvolution t‖ ≤
      4 * spinRadialResidualConstant ℓ k * Real.sqrt t := by
  by_cases hT : t ≤ spinRadialResidualTime ℓ k
  · rw [spinRadialCorrectedEvolution, dif_pos (show 0 < t ∧ t ≤ spinRadialResidualTime ℓ k from ⟨ht, hT⟩), radialGaussianEvolution_positive ht]
    exact spinRadialCorrectedOperator_error_norm ℓ k hℓ t ht hT
  · rw [spinRadialCorrectedEvolution, dif_neg (show ¬(0 < t ∧ t ≤ spinRadialResidualTime ℓ k) from fun h => hT h.2), sub_self, norm_zero]
    have hC := spinRadialResidualConstant_pos ℓ k
    positivity

theorem spinRadialCorrectedEvolution_initial (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (u : RadialL2) :
    Tendsto (fun t => spinRadialCorrectedEvolution ℓ k hℓ t u) (𝓝[>] (0 : ℝ)) (𝓝 u) := by
  have hz : Tendsto (fun t : ℝ => 4 * spinRadialResidualConstant ℓ k * Real.sqrt t * ‖u‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hh := ((Real.continuous_sqrt.tendsto 0).comp
      (tendsto_id'.mpr nhdsWithin_le_nhds : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0))).const_mul
      (4 * spinRadialResidualConstant ℓ k)
    simpa only [Real.sqrt_zero, mul_zero, zero_mul] using hh.mul_const ‖u‖
  have he : Tendsto (fun t => spinRadialCorrectedEvolution ℓ k hℓ t u - radialGaussianEvolution t u)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hz
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    change ‖spinRadialCorrectedEvolution ℓ k hℓ t u - radialGaussianEvolution t u‖ ≤ _
    rw [← ContinuousLinearMap.sub_apply]
    exact ((spinRadialCorrectedEvolution ℓ k hℓ t - radialGaussianEvolution t).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (spinRadialCorrectedEvolution_error ℓ k hℓ ht) (norm_nonneg u))
  have hh := he.add (radialGaussianEvolution_initial u)
  simpa only [sub_add_cancel, zero_add] using hh

end ArithCoh.Jorgenson.Degeneration.Spin
