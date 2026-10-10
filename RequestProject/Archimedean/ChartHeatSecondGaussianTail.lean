module

public import RequestProject.Archimedean.ChartHeatSecondGaussianMajorant

/-! A cutoff defect in either intermediate endpoint is exponentially small
for the common full-product Gaussian, even for a nonradial cutoff. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

theorem chartHeatSecondGaussianMajorant_tail {c d ε s r : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε)
    (hs : s ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) s) (p q : ℂ)
    (hoff : d ≤ ε * ‖p‖ ∨ d ≤ ε * ‖q‖) :
    chartHeatSecondGaussianMajorant c ((s,r),(p,q)) ≤
      Real.exp (-(c / 2) * (d / ε) ^ 2) *
        chartHeatSecondGaussianMajorant (c / 2) ((s,r),(p,q)) := by
  let E := chartHeatSecondGaussianEnergy (1-s) (s-r) r p q
  have hu : 0 < 1-s := sub_pos.mpr hs.2
  have hv : 0 < s-r := sub_pos.mpr hr.2
  have hw : 0 < r := hr.1
  have hE : 0 ≤ E := (chartHeatSecondGaussianEnergy_components hu hv hw p q).1
  obtain ⟨hp, hq, hvp, hwq⟩ := chartHeatSecondGaussianEnergy_norms hu hv hw
    (by linarith [hs.1]) (hr.2.trans hs.2).le p q
  have hdist : d / ε ≤ Real.sqrt E := by
    apply (div_le_iff₀ hε).mpr
    rcases hoff with hoff | hoff
    · exact hoff.trans (by simpa only [mul_comm ε] using mul_le_mul_of_nonneg_left hp hε.le)
    · exact hoff.trans (by simpa only [mul_comm ε] using mul_le_mul_of_nonneg_left hq hε.le)
  have hsquare : (d / ε) ^ 2 ≤ E := (Real.le_sqrt (by positivity) hE).mp hdist
  have hsplit : Real.exp (-c * E) = Real.exp (-(c/2) * E) * Real.exp (-(c/2) * E) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp : Real.exp (-(c/2) * E) ≤ Real.exp (-(c/2) * (d/ε)^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsquare (by linarith))
  rw [chartHeatSecondGaussianMajorant_formula c hs hr,
    chartHeatSecondGaussianMajorant_formula (c/2) hs hr]
  change Real.exp (-c * E) / _ ≤ _
  rw [hsplit]
  calc
    _ ≤ (Real.exp (-(c/2) * (d/ε)^2) * Real.exp (-(c/2) * E)) /
        ((1-s) * (s-r) * r * Real.sqrt (s-r) * Real.sqrt r) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg _)) (by positivity)
    _ = _ := by ring

theorem chartHeatSecondGaussianTail_factor_le {c d ε : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Real.exp (-(c/2) * (d/ε)^2) ≤ (2 / (c * d ^ 2)) * ε := by
  let a := c * d ^ 2 / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have h := real_pow_mul_exp_neg_le_factorial_div 1 ha
    (by positivity : 0 ≤ 1 / ε ^ 2)
  norm_num only [pow_one, Nat.factorial_one, Nat.cast_one] at h
  have harg : -a * (1 / ε ^ 2) = -(c/2) * (d/ε)^2 := by dsimp [a]; ring
  rw [harg] at h
  have hscaled := mul_le_mul_of_nonneg_left h (sq_nonneg ε)
  have hsmall : Real.exp (-(c/2) * (d/ε)^2) ≤ ε ^ 2 / a := by
    calc
      _ = ε ^ 2 * ((1 / ε ^ 2) * Real.exp (-(c/2) * (d/ε)^2)) := by
        field_simp [hε.ne']
      _ ≤ ε ^ 2 * (1 / a) := hscaled
      _ = _ := by ring
  calc
    _ ≤ ε ^ 2 / a := hsmall
    _ ≤ ε / a := div_le_div_of_nonneg_right (by nlinarith) ha.le
    _ = _ := by dsimp [a]; ring

end ArithCoh.Archimedean
