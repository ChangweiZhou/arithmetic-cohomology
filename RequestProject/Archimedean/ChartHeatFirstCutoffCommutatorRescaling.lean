module

public import RequestProject.Archimedean.ChartHeatLocalResidualComparisonBounds
public import RequestProject.Archimedean.ChartHeatGaussianKernelRescaling
public import RequestProject.Archimedean.ChartHeatFirstGaussianMajorant

/-! Exact rescaling of the actual first differential-cutoff correction.
The full and unit residuals retain their original source-density factors.
The only support input is the proved locality of their literal difference. -/

@[expose] public noncomputable section

open TopologicalSpace Set MeasureTheory
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

theorem chartHeatGaussianBase_rescaled_norm_le (Q : ℂ) {c B ε t : ℝ}
    (hε : 0 < ε) (ht : 0 < t) (x p q : ℂ)
    (hQ : ‖Q‖ ≤ B/(ε^2*t)*
      Real.exp (-c*‖x+ε • p-(x+ε • q)‖^2/(ε^2*t))) :
    ‖ε^2 • Q‖ ≤ B*‖chartHeatSecondGaussianBase c t p q‖ := by
  have hraw : ‖Q‖ ≤ B*‖chartHeatSecondGaussianBase c (ε^2*t)
      (x+ε • p) (x+ε • q)‖ := by
    rw [chartHeatGaussianBase_norm_formula c (mul_pos (sq_pos_of_pos hε) ht)]
    convert hQ using 1 <;> ring
  calc
    ‖ε^2 • Q‖ = ε^2*‖Q‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
    _ ≤ ε^2*(B*‖chartHeatSecondGaussianBase c (ε^2*t)
        (x+ε • p) (x+ε • q)‖) :=
      mul_le_mul_of_nonneg_left hraw (sq_nonneg ε)
    _ = B*‖ε^2 • chartHeatSecondGaussianBase c (ε^2*t)
        (x+ε • p) (x+ε • q)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
      ring
    _ = _ := by rw [chartHeatGaussianBase_rescale c hε ht]

theorem chartHeatGaussianResidual_rescaled_norm_le (J : ℂ) {c C ε t : ℝ}
    (hε : 0 < ε) (ht : 0 < t) (x p q : ℂ)
    (hJ : ‖J‖ ≤ (C/Real.sqrt (ε^2*t))/(ε^2*t)*
      Real.exp (-c*‖x+ε • p-(x+ε • q)‖^2/(ε^2*t))) :
    ‖ε^3 • J‖ ≤ C*‖chartHeatSecondGaussianResidual c t p q‖ := by
  have hraw : ‖J‖ ≤ C*‖chartHeatSecondGaussianResidual c (ε^2*t)
      (x+ε • p) (x+ε • q)‖ := by
    rw [chartHeatGaussianResidual_norm_formula c (mul_pos (sq_pos_of_pos hε) ht)]
    convert hJ using 1 <;> ring
  have hε3 : 0 ≤ ε^3 := pow_nonneg hε.le _
  calc
    ‖ε^3 • J‖ = ε^3*‖J‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε3]
    _ ≤ ε^3*(C*‖chartHeatSecondGaussianResidual c (ε^2*t)
        (x+ε • p) (x+ε • q)‖) := mul_le_mul_of_nonneg_left hraw hε3
    _ = C*‖ε^3 • chartHeatSecondGaussianResidual c (ε^2*t)
        (x+ε • p) (x+ε • q)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε3]
      ring
    _ = _ := by rw [chartHeatGaussianResidual_rescale c hε ht]

def chartHeatFirstCutoffCommutatorRescaledDensity {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (ε : ℝ) (x : ℂ) (z : ℝ × ℂ) : ℂ :=
  ε^4 • (chartHeatLocalizedFirstKernel A ψ (ε^2*(1-z.1)) x (x+ε • z.2) *
    chartHeatLocalizedCutoffCommutator A H hA hH hApos hHpos ψ
      (ε^2*z.1) (x+ε • z.2) x)

theorem chartHeatFirstCutoffCommutatorRescaledDensity_eq_difference {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (ε : ℝ) (x : ℂ) (z : ℝ × ℂ) :
    chartHeatFirstCutoffCommutatorRescaledDensity A H hA hH hApos hHpos ψ ε x z =
      ε^4 •
        (chartHeatLocalizedFirstKernel A ψ (ε^2*(1-z.1)) x (x+ε • z.2) *
            chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ
              (ε^2*z.1) (x+ε • z.2) x -
          chartHeatLocalizedFirstKernel A ψ (ε^2*(1-z.1)) x (x+ε • z.2) *
            chartHeatLocalizedUnitResidual A H ψ (ε^2*z.1) (x+ε • z.2) x) := by
  simp only [chartHeatFirstCutoffCommutatorRescaledDensity,
    chartHeatLocalizedCutoffCommutator, mul_sub]

theorem chartHeatFirstCutoffCommutatorRescaledDensity_norm_le {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) {c B C ε v : ℝ} (hB : 0 ≤ B)
    (hQ : ∀ t > 0, t ≤ 1 → ∀ y z : ℂ,
      ‖chartHeatLocalizedFirstKernel A ψ t y z‖ ≤ B/t*Real.exp (-c*‖y-z‖^2/t))
    (hJ : ∀ t > 0, t ≤ 1 → ∀ y z : ℂ,
      ‖chartHeatLocalizedCutoffCommutator A H hA hH hApos hHpos ψ t y z‖ ≤
        (C/Real.sqrt t)/t*Real.exp (-c*‖y-z‖^2/t))
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hv : v ∈ Ioo (0 : ℝ) 1) (x p : ℂ) :
    ‖chartHeatFirstCutoffCommutatorRescaledDensity A H hA hH hApos hHpos ψ ε x (v,p)‖ ≤
      (B*C/ε)*chartHeatFirstGaussianMajorant c (v,p) := by
  have hu : 0 < 1-v := sub_pos.mpr hv.2
  have hε2 : ε^2 ≤ 1 := by
    nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε1)]
  have hu1 : ε^2*(1-v) ≤ 1 := by
    calc
      ε^2*(1-v) ≤ ε^2*1 := mul_le_mul_of_nonneg_left (by linarith [hv.1]) (sq_nonneg ε)
      _ ≤ 1 := by simpa only [mul_one] using hε2
  have hv1 : ε^2*v ≤ 1 := by
    calc
      ε^2*v ≤ ε^2*1 := mul_le_mul_of_nonneg_left hv.2.le (sq_nonneg ε)
      _ ≤ 1 := by simpa only [mul_one] using hε2
  have hQs : ‖ε^2 • chartHeatLocalizedFirstKernel A ψ (ε^2*(1-v)) x (x+ε • p)‖ ≤
      B*‖chartHeatSecondGaussianBase c (1-v) 0 p‖ := by
    apply chartHeatGaussianBase_rescaled_norm_le _ hε hu x 0 p
    simpa only [smul_zero, add_zero] using
      hQ (ε^2*(1-v)) (mul_pos (sq_pos_of_pos hε) hu) hu1 x (x+ε • p)
  have hJs : ‖ε^3 • chartHeatLocalizedCutoffCommutator A H hA hH hApos hHpos ψ
      (ε^2*v) (x+ε • p) x‖ ≤ C*‖chartHeatSecondGaussianResidual c v p 0‖ := by
    apply chartHeatGaussianResidual_rescaled_norm_le _ hε hv.1 x p 0
    simpa only [smul_zero, add_zero] using
      hJ (ε^2*v) (mul_pos (sq_pos_of_pos hε) hv.1) hv1 (x+ε • p) x
  rw [chartHeatFirstCutoffCommutatorRescaledDensity,
    chartHeat_first_rescaled_product _ _ hε.ne', norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hε), norm_mul]
  calc
    _ ≤ ε⁻¹*((B*‖chartHeatSecondGaussianBase c (1-v) 0 p‖)*
        (C*‖chartHeatSecondGaussianResidual c v p 0‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hQs hJs (norm_nonneg _) (mul_nonneg hB (norm_nonneg _)))
        (inv_nonneg.mpr hε.le)
    _ = _ := by rw [chartHeatFirstGaussianMajorant, norm_mul]; ring

theorem chartHeatFirstCutoffCommutatorRescaledDensity_nonzero_distance {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) {d ε v : ℝ} {x : ℂ}
    (hflat : ∀ z ∈ Metric.ball x d, ψ z = 1) (hε : 0 < ε) (hv : 0 < v) (p : ℂ)
    (hne : chartHeatFirstCutoffCommutatorRescaledDensity A H hA hH hApos hHpos ψ ε x (v,p) ≠ 0) :
    d ≤ ε*‖p‖ := by
  have hJ : chartHeatLocalizedCutoffCommutator A H hA hH hApos hHpos ψ
      (ε^2*v) (x+ε • p) x ≠ 0 := by
    intro hzero
    apply hne
    simp only [chartHeatFirstCutoffCommutatorRescaledDensity, hzero, mul_zero, smul_zero]
  simpa only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε] using
    chartHeatLocalizedCutoffCommutator_nonzero_distance A H hA hH hApos hHpos ψ hflat
      (mul_pos (sq_pos_of_pos hε) hv) (x+ε • p) x hJ

theorem exists_chartHeatFirstCutoffCommutatorRescaledBound {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1) :
    ∃ c > 0, ∃ B > 0, ∃ C > 0, ∀ ε > 0, ε ≤ 1 →
      ∀ v ∈ Ioo (0 : ℝ) 1, ∀ x p : ℂ,
        ‖chartHeatFirstCutoffCommutatorRescaledDensity A H hA hH hApos hHpos ψ ε x (v,p)‖ ≤
          (B*C/ε)*chartHeatFirstGaussianMajorant c (v,p) := by
  obtain ⟨c,hc,B,hB,C,hC,hbound⟩ :=
    exists_chartHeatLocalResidualComparisonBounds A H hA hH hApos hHpos ψ hψ
  refine ⟨c,hc,B,hB,C,hC,?_⟩
  intro ε hε hε1 v hv x p
  exact chartHeatFirstCutoffCommutatorRescaledDensity_norm_le A H hA hH hApos hHpos ψ hB.le
    (fun t ht ht1 y z => (hbound t ht ht1 y z).1)
    (fun t ht ht1 y z => (hbound t ht ht1 y z).2.2.2) hε hε1 hv x p

end ArithCoh.Archimedean
