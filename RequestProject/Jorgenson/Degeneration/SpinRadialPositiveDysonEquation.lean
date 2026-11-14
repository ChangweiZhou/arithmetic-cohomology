module
public import RequestProject.Jorgenson.Degeneration.SpinRadialPositiveDysonInsertion

/-! Literal integral equation of the constructed convergent perturbation series.
The series/integral exchange uses produced joint integrability and Gaussian
majorants; it is not a supplied Volterra identity. -/
@[expose] public noncomputable section
open MeasureTheory Set
namespace ArithCoh.Jorgenson.Degeneration.Spin

def radialPositiveDysonSum (ℓ k t x y : ℝ) : ℝ :=
  ∑' n : ℕ, radialPositiveDysonTerm ℓ k n t x y

theorem radialPositiveDysonInsertionConstant_hasSum (ℓ k t : ℝ) :
    HasSum (radialPositiveDysonInsertionConstant ℓ k t)
      (radialPositiveWeightBound ℓ k * Real.exp (radialPositiveWeightBound ℓ k * t)) := by
  have hh : HasSum (fun n : ℕ => radialPositiveWeightBound ℓ k * ((radialPositiveWeightBound ℓ k * t) ^ n / n.factorial))
      (radialPositiveWeightBound ℓ k * Real.exp (radialPositiveWeightBound ℓ k * t)) := by
    simpa only [← Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (radialPositiveWeightBound ℓ k * t)).mul_left (radialPositiveWeightBound ℓ k)
  exact hh.congr_fun (fun n => by dsimp [radialPositiveDysonInsertionConstant]; ring)

theorem radialPositiveDysonInsertion_hasSum_integral (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    HasSum (fun n : ℕ => ∫ p : ℝ × ℝ,
      radialPositiveDysonInsertion ℓ k n t x y p ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod volume)
      (∫ p : ℝ × ℝ, radialGaussianKernel (t * (1 - p.1)) x p.2 * radialPositiveWeight ℓ k p.2 *
        radialPositiveDysonSum ℓ k (t * p.1) p.2 y ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
  have hs := radialPositiveDysonInsertionConstant_hasSum ℓ k t
  apply hasSum_integral_of_dominated_convergence
    (fun n p => radialPositiveDysonInsertionConstant ℓ k t n * radialGaussianTimeBridge t x y p)
  · intro n
    exact (radialPositiveDysonInsertion_measurable ℓ k hℓ n t x y).aestronglyMeasurable
  · intro n
    filter_upwards [radialGaussianTimeBridge_ae_time] with p hp
    rw [Real.norm_eq_abs,abs_of_nonneg (radialPositiveDysonInsertion_nonneg ℓ k hℓ n ht x y hp)]
    exact radialPositiveDysonInsertion_bound ℓ k hℓ n ht x y hp
  · exact ae_of_all _ fun p => (hs.mul_right (radialGaussianTimeBridge t x y p)).summable
  · have he : (fun p : ℝ × ℝ => ∑' n, radialPositiveDysonInsertionConstant ℓ k t n * radialGaussianTimeBridge t x y p) =
        fun p => (radialPositiveWeightBound ℓ k * Real.exp (radialPositiveWeightBound ℓ k * t)) * radialGaussianTimeBridge t x y p :=
      funext fun p => (hs.mul_right (radialGaussianTimeBridge t x y p)).tsum_eq
    rw [he]
    exact (radialGaussianTimeBridge_integrable ht x y).const_mul _
  · exact ae_of_all _ fun p =>
      (radialPositiveDysonTerm_summable_all_time ℓ k hℓ (t * p.1) p.2 y).hasSum.mul_left
        (radialGaussianKernel (t * (1 - p.1)) x p.2 * radialPositiveWeight ℓ k p.2)

theorem radialPositiveDysonSum_equation (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    radialPositiveDysonSum ℓ k t x y = radialGaussianKernel t x y +
      t * ∫ u in Ioo (0 : ℝ) 1, ∫ z,
        radialGaussianKernel (t * (1 - u)) x z * radialPositiveWeight ℓ k z *
          radialPositiveDysonSum ℓ k (t * u) z y := by
  have hi := radialPositiveDysonInsertion_hasSum_integral ℓ k hℓ ht x y
  have hint : Integrable (fun p : ℝ × ℝ =>
        radialGaussianKernel (t * (1 - p.1)) x p.2 * radialPositiveWeight ℓ k p.2 *
          radialPositiveDysonSum ℓ k (t * p.1) p.2 y)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
    have hm : Measurable (fun p : ℝ × ℝ =>
        radialGaussianKernel (t * (1 - p.1)) x p.2 * radialPositiveWeight ℓ k p.2 *
          radialPositiveDysonSum ℓ k (t * p.1) p.2 y) := by
      apply measurable_of_tendsto_metrizable
        (fun j => Finset.measurable_sum (Finset.range j) (fun n _ => radialPositiveDysonInsertion_measurable ℓ k hℓ n t x y))
      apply tendsto_pi_nhds.mpr
      intro p
      exact ((radialPositiveDysonTerm_summable_all_time ℓ k hℓ (t * p.1) p.2 y).hasSum.mul_left
        (radialGaussianKernel (t * (1 - p.1)) x p.2 * radialPositiveWeight ℓ k p.2)).tendsto_sum_nat
    have hs := radialPositiveDysonInsertionConstant_hasSum ℓ k t
    apply ((radialGaussianTimeBridge_integrable ht x y).const_mul
      (radialPositiveWeightBound ℓ k * Real.exp (radialPositiveWeightBound ℓ k * t))).mono' hm.aestronglyMeasurable
    filter_upwards [radialGaussianTimeBridge_ae_time] with p hp
    have hb := (radialPositiveDysonTerm_summable_all_time ℓ k hℓ (t * p.1) p.2 y).mul_left
      (radialGaussianKernel (t * (1 - p.1)) x p.2 * radialPositiveWeight ℓ k p.2)
    have hnon : 0 ≤ radialGaussianKernel (t * (1 - p.1)) x p.2 * radialPositiveWeight ℓ k p.2 *
        radialPositiveDysonSum ℓ k (t * p.1) p.2 y := by
      exact mul_nonneg (mul_nonneg (radialGaussianKernel_nonneg _ _ _) (radialPositiveWeight_nonneg ℓ k hℓ _))
        (tsum_nonneg (fun n => radialPositiveDysonTerm_nonneg ℓ k hℓ n (mul_pos ht hp.1) _ _))
    rw [Real.norm_eq_abs,abs_of_nonneg hnon]
    have hh := hb.tsum_le_tsum (fun n => radialPositiveDysonInsertion_bound ℓ k hℓ n ht x y hp)
      (hs.mul_right (radialGaussianTimeBridge t x y p)).summable
    rw [(hs.mul_right (radialGaussianTimeBridge t x y p)).tsum_eq] at hh
    change (∑' n, (radialGaussianKernel (t * (1 - p.1)) x p.2 * radialPositiveWeight ℓ k p.2) *
      radialPositiveDysonTerm ℓ k n (t * p.1) p.2 y) ≤ _ at hh
    rw [tsum_mul_left] at hh
    exact hh
  rw [integral_prod _ hint] at hi
  have htseries := hi.mul_left t
  have he (n : ℕ) : t * (∫ p : ℝ × ℝ, radialPositiveDysonInsertion ℓ k n t x y p
      ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod volume) = radialPositiveDysonTerm ℓ k (n + 1) t x y := by
    rw [integral_prod _ (radialPositiveDysonInsertion_integrable ℓ k hℓ n ht x y)]
    rfl
  have htail : HasSum (fun n => radialPositiveDysonTerm ℓ k (n + 1) t x y)
      (t * ∫ u in Ioo (0 : ℝ) 1, ∫ z,
        radialGaussianKernel (t * (1 - u)) x z * radialPositiveWeight ℓ k z *
          radialPositiveDysonSum ℓ k (t * u) z y) := htseries.congr_fun (fun n => (he n).symm)
  exact (radialPositiveDysonTerm_summable ℓ k hℓ ht x y).tsum_eq_zero_add.trans
    (by rw [htail.tsum_eq]; rfl)

end ArithCoh.Jorgenson.Degeneration.Spin
