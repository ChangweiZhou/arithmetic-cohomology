module

public import RequestProject.Archimedean.ChartHeatGaussianPolynomialIntegrability
public import RequestProject.Archimedean.HeatKernelMassSupProfile

/-! Exact planar Gaussian integration turns actual pointwise kernel bounds
into the row, column, and supremum envelopes used by the Volterra producers. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

theorem chartHeatGaussianPlane_majorant {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (b : ℝ) (x : ℂ) :
    Integrable (fun z : ℂ => b / t * Real.exp (-(c / t) * ‖z - x‖ ^ 2)) ∧
      (∫ z : ℂ, b / t * Real.exp (-(c / t) * ‖z - x‖ ^ 2)) = (Real.pi / c) * b := by
  have hi : (∫ z : ℂ, Real.exp (-(c / t) * ‖z - x‖ ^ 2)) = Real.pi / (c / t) := by
    rw [integral_sub_right_eq_self (fun r : ℂ => Real.exp (-(c / t) * ‖r‖ ^ 2)) x,
      integral_chartHeatGaussian_plane (div_pos hc ht)]
  have hg : Integrable (fun z : ℂ => Real.exp (-(c / t) * ‖z - x‖ ^ 2)) := by
    apply Integrable.of_integral_ne_zero
    rw [hi]
    exact div_ne_zero Real.pi_ne_zero (div_ne_zero hc.ne' ht.ne')
  refine ⟨hg.const_mul (b / t), ?_⟩
  rw [integral_const_mul, hi]
  field_simp [hc.ne', ht.ne']
  <;> ring

theorem integrable_norm_chartHeatGaussianBounded {f : ℂ → ℂ} {c t b : ℝ}
    (hc : 0 < c) (ht : 0 < t) (x : ℂ) (hf : Measurable f)
    (hbound : ∀ z, ‖f z‖ ≤ b / t * Real.exp (-(c / t) * ‖z - x‖ ^ 2)) :
    Integrable f ∧ (∫ z : ℂ, ‖f z‖) ≤ (Real.pi / c) * b := by
  obtain ⟨hg, hgi⟩ := chartHeatGaussianPlane_majorant hc ht b x
  have hfi : Integrable f := hg.mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall hbound)
  exact ⟨hfi, (integral_mono hfi.norm hg hbound).trans_eq hgi⟩

/-- The common factor `1+π/c` covers both the exact planar mass and the
pointwise Gaussian maximum, uniformly in time and both endpoints. -/
theorem chartHeatGaussianPlaneKernelEnvelope
    {K : ℝ → ℂ → ℂ → ℂ} {b : ℝ → ℝ} {c T : ℝ}
    (hc : 0 < c)
    (hK : Measurable (fun q : ℝ × ℂ × ℂ => K q.1 q.2.1 q.2.2))
    (hb : ∀ t, 0 < t → t ≤ T → 0 ≤ b t)
    (hbound : ∀ t, 0 < t → t ≤ T → ∀ x y,
      ‖K t x y‖ ≤ b t / t * Real.exp (-c * ‖x - y‖ ^ 2 / t)) :
    MeasureHeatKernelEnvelope (volume : Measure ℂ) K
      (fun t => (1 + Real.pi / c) * b t) T := by
  have hprofile (t : ℝ) (ht : 0 < t) (htT : t ≤ T) :
      (Real.pi / c) * b t ≤ (1 + Real.pi / c) * b t := by
    nlinarith [hb t ht htT]
  have hrow (t : ℝ) (ht : 0 < t) (htT : t ≤ T) (x : ℂ) :
      Integrable (K t x) ∧ (∫ y : ℂ, ‖K t x y‖) ≤ (1 + Real.pi / c) * b t := by
    have hm : Measurable (K t x) := hK.comp
      (show Measurable (fun y : ℂ => (t, x, y)) from by fun_prop)
    have hpoint (y : ℂ) : ‖K t x y‖ ≤ b t / t * Real.exp (-(c / t) * ‖y - x‖ ^ 2) := by
      calc
        _ ≤ b t / t * Real.exp (-c * ‖x - y‖ ^ 2 / t) := hbound t ht htT x y
        _ = _ := by
          rw [norm_sub_rev x y]
          congr 1
          congr 1
          ring
    obtain ⟨hi, hmass⟩ := integrable_norm_chartHeatGaussianBounded hc ht x hm hpoint
    exact ⟨hi, hmass.trans (hprofile t ht htT)⟩
  have hcol (t : ℝ) (ht : 0 < t) (htT : t ≤ T) (y : ℂ) :
      Integrable (fun x => K t x y) ∧
        (∫ x : ℂ, ‖K t x y‖) ≤ (1 + Real.pi / c) * b t := by
    have hm : Measurable (fun x => K t x y) := hK.comp
      (show Measurable (fun x : ℂ => (t, x, y)) from by fun_prop)
    have hpoint (x : ℂ) : ‖K t x y‖ ≤ b t / t * Real.exp (-(c / t) * ‖x - y‖ ^ 2) := by
      calc
        _ ≤ b t / t * Real.exp (-c * ‖x - y‖ ^ 2 / t) := hbound t ht htT x y
        _ = _ := by
          congr 1
          congr 1
          ring
    obtain ⟨hi, hmass⟩ := integrable_norm_chartHeatGaussianBounded hc ht y hm hpoint
    exact ⟨hi, hmass.trans (hprofile t ht htT)⟩
  refine
    { measurable := hK
      nonneg := fun t ht htT => mul_nonneg (by positivity) (hb t ht htT)
      row_integrable := fun t ht htT x => (hrow t ht htT x).1
      column_integrable := fun t ht htT y => (hcol t ht htT y).1
      row_mass := fun t ht htT x => (hrow t ht htT x).2
      column_mass := fun t ht htT y => (hcol t ht htT y).2
      sup_bound := ?_ }
  intro t ht htT x y
  have he : Real.exp (-c * ‖x - y‖ ^ 2 / t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _)) ht.le)
  calc
    _ ≤ b t / t * Real.exp (-c * ‖x - y‖ ^ 2 / t) := hbound t ht htT x y
    _ ≤ b t / t * 1 := mul_le_mul_of_nonneg_left he (div_nonneg (hb t ht htT) ht.le)
    _ = b t / t := mul_one _
    _ ≤ _ := div_le_div_of_nonneg_right
      (by nlinarith [mul_nonneg (div_nonneg Real.pi_pos.le hc.le) (hb t ht htT)]) ht.le

end ArithCoh.Archimedean
