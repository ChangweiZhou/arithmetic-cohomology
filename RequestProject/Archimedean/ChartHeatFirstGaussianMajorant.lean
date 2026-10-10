module

public import RequestProject.Archimedean.ChartHeatSecondGaussianMajorant
public import RequestProject.Archimedean.ChartHeatTimeConvolution

/-! The genuine joint Gaussian majorant and off-disk tail for a first
correction. Absolute integrability comes from the actual Gaussian envelopes. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

def chartHeatFirstUnitProductMeasure : Measure (ℝ × ℂ) :=
  (volume.restrict (Ioo (0 : ℝ) 1)).prod volume

def chartHeatFirstGaussianMajorant (c : ℝ) (z : ℝ × ℂ) : ℝ :=
  ‖chartHeatSecondGaussianBase c (1-z.1) 0 z.2 *
    chartHeatSecondGaussianResidual c z.1 z.2 0‖

theorem integrable_chartHeatFirstGaussianMajorant {c : ℝ} (hc : 0 < c) :
    Integrable (chartHeatFirstGaussianMajorant c) chartHeatFirstUnitProductMeasure := by
  obtain ⟨hQ,hJ⟩ := chartHeatSecondGaussian_envelopes (T := 1) hc
  have hpq : IntegrableOn (fun s : ℝ => (1+Real.pi/c)*((1+Real.pi/c)/Real.sqrt s))
      (Ioo (0 : ℝ) 1) := by
    have hi : Integrable (fun s : ℝ => (Real.sqrt s)⁻¹)
        (volume.restrict (Ioo (0 : ℝ) 1)) := integrableOn_chartHeatTime_inv_sqrt zero_lt_one
    simpa only [IntegrableOn,div_eq_mul_inv,mul_assoc] using
      hi.const_mul ((1+Real.pi/c)*(1+Real.pi/c))
  exact (integrable_measureHeatConvolution_time_space_product (volume : Measure ℂ)
    hQ hJ zero_lt_one le_rfl hpq (0 : ℂ) 0).norm

theorem chartHeatFirstGaussianMajorant_formula (c : ℝ) {v : ℝ}
    (hv : v ∈ Ioo (0 : ℝ) 1) (p : ℂ) :
    chartHeatFirstGaussianMajorant c (v,p) =
      Real.exp (-c*(‖p‖^2/(1-v)+‖p‖^2/v))/((1-v)*v*Real.sqrt v) := by
  have hu : 0 < 1-v := sub_pos.mpr hv.2
  simp only [chartHeatFirstGaussianMajorant, chartHeatSecondGaussianResidual,
    chartHeatSecondGaussianBase, norm_mul, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_inv, zero_sub, norm_neg, sub_zero, abs_of_pos hu,
    abs_of_pos hv.1, abs_of_nonneg (Real.sqrt_nonneg v), abs_of_pos (Real.exp_pos _)]
  calc
    _ = (Real.exp (-c*‖p‖^2/(1-v))*Real.exp (-c*‖p‖^2/v))/((1-v)*v*Real.sqrt v) := by
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ = _ := by
      rw [← Real.exp_add]
      congr 2
      ring

theorem chartHeatFirstGaussianMajorant_tail {c d ε v : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε)
    (hv : v ∈ Ioo (0 : ℝ) 1) (p : ℂ) (hoff : d ≤ ε*‖p‖) :
    chartHeatFirstGaussianMajorant c (v,p) ≤
      Real.exp (-(c/2)*(d/ε)^2)*chartHeatFirstGaussianMajorant (c/2) (v,p) := by
  let E := ‖p‖^2/(1-v)+‖p‖^2/v
  have hu : 0 < 1-v := sub_pos.mpr hv.2
  have hpE : ‖p‖^2 ≤ E := by
    have hp : ‖p‖^2 ≤ ‖p‖^2/(1-v) := (le_div_iff₀ hu).mpr (by
      calc
        ‖p‖^2*(1-v) ≤ ‖p‖^2*1 :=
          mul_le_mul_of_nonneg_left (by linarith [hv.1]) (sq_nonneg _)
        _ = ‖p‖^2 := mul_one _)
    exact hp.trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hv.1.le))
  have hdist : d/ε ≤ ‖p‖ := (div_le_iff₀ hε).mpr (by simpa only [mul_comm ε] using hoff)
  have hsquare : (d/ε)^2 ≤ E :=
    ((sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hdist).trans hpE
  have he : Real.exp (-c*E) = Real.exp (-(c/2)*E)*Real.exp (-(c/2)*E) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have htail : Real.exp (-(c/2)*E) ≤ Real.exp (-(c/2)*(d/ε)^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsquare (by linarith))
  rw [chartHeatFirstGaussianMajorant_formula c hv, chartHeatFirstGaussianMajorant_formula (c/2) hv]
  change Real.exp (-c*E)/_ ≤ _
  rw [he]
  calc
    _ ≤ (Real.exp (-(c/2)*(d/ε)^2)*Real.exp (-(c/2)*E))/((1-v)*v*Real.sqrt v) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right htail (Real.exp_nonneg _))
        (mul_nonneg (mul_nonneg hu.le hv.1.le) (Real.sqrt_nonneg _))
    _ = _ := by ring

end ArithCoh.Archimedean
