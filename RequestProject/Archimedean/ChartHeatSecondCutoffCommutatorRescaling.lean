module

public import RequestProject.Archimedean.ChartHeatFirstCutoffCommutatorRescaling
public import RequestProject.Archimedean.ChartHeatSecondGaussianTail

/-! Exact rescaling and actual support for the difference of the second
full and unit corrections. Both original residual factors are retained,
and the product remains Q * (E * E). -/

@[expose] public noncomputable section

open TopologicalSpace Set MeasureTheory
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

def chartHeatSecondCutoffCommutatorRescaledDensity {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (ε : ℝ) (x : ℂ) (z : (ℝ × ℝ) × (ℂ × ℂ)) : ℂ :=
  if z.1.2 < z.1.1 then
    ε^8 • (chartHeatLocalizedFirstKernel A ψ (ε^2*(1-z.1.1)) x (x+ε • z.2.1) *
      (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ
          (ε^2*(z.1.1-z.1.2)) (x+ε • z.2.1) (x+ε • z.2.2) *
        chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ
          (ε^2*z.1.2) (x+ε • z.2.2) x -
        chartHeatLocalizedUnitResidual A H ψ
          (ε^2*(z.1.1-z.1.2)) (x+ε • z.2.1) (x+ε • z.2.2) *
        chartHeatLocalizedUnitResidual A H ψ (ε^2*z.1.2) (x+ε • z.2.2) x))
  else 0

theorem chartHeatSecondCutoffCommutatorRescaledDensity_norm_le {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) {c B C ε s r : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hQ : ∀ t > 0, t ≤ 1 → ∀ y z : ℂ,
      ‖chartHeatLocalizedFirstKernel A ψ t y z‖ ≤ B/t*Real.exp (-c*‖y-z‖^2/t))
    (hF : ∀ t > 0, t ≤ 1 → ∀ y z : ℂ,
      ‖chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ t y z‖ ≤
        (C/Real.sqrt t)/t*Real.exp (-c*‖y-z‖^2/t))
    (hU : ∀ t > 0, t ≤ 1 → ∀ y z : ℂ,
      ‖chartHeatLocalizedUnitResidual A H ψ t y z‖ ≤
        (C/Real.sqrt t)/t*Real.exp (-c*‖y-z‖^2/t))
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hr : r ∈ Ioo (0 : ℝ) s) (x p q : ℂ) :
    ‖chartHeatSecondCutoffCommutatorRescaledDensity A H hA hH hApos hHpos ψ ε x ((s,r),(p,q))‖ ≤
      (2*B*C^2)*chartHeatSecondGaussianMajorant c ((s,r),(p,q)) := by
  have hu : 0 < 1-s := sub_pos.mpr hs.2
  have hv : 0 < s-r := sub_pos.mpr hr.2
  have hw : 0 < r := hr.1
  have hε2 : ε^2 ≤ 1 := by
    nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε1)]
  have htime {a : ℝ} (ha : a ≤ 1) : ε^2*a ≤ 1 := by
    calc
      ε^2*a ≤ ε^2*1 := mul_le_mul_of_nonneg_left ha (sq_nonneg ε)
      _ ≤ 1 := by simpa only [mul_one] using hε2
  have hu1 : ε^2*(1-s) ≤ 1 := htime (by linarith [hs.1])
  have hv1 : ε^2*(s-r) ≤ 1 := htime (by linarith [hs.2,hr.1])
  have hw1 : ε^2*r ≤ 1 := htime (hr.2.trans hs.2).le
  have hQs : ‖ε^2 • chartHeatLocalizedFirstKernel A ψ (ε^2*(1-s)) x (x+ε • p)‖ ≤
      B*‖chartHeatSecondGaussianBase c (1-s) 0 p‖ := by
    apply chartHeatGaussianBase_rescaled_norm_le _ hε hu x 0 p
    simpa only [smul_zero,add_zero] using
      hQ (ε^2*(1-s)) (mul_pos (sq_pos_of_pos hε) hu) hu1 x (x+ε • p)
  have hF1 : ‖ε^3 • chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ
      (ε^2*(s-r)) (x+ε • p) (x+ε • q)‖ ≤
      C*‖chartHeatSecondGaussianResidual c (s-r) p q‖ := by
    apply chartHeatGaussianResidual_rescaled_norm_le _ hε hv x p q
    exact hF (ε^2*(s-r)) (mul_pos (sq_pos_of_pos hε) hv) hv1 (x+ε • p) (x+ε • q)
  have hF2 : ‖ε^3 • chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ
      (ε^2*r) (x+ε • q) x‖ ≤ C*‖chartHeatSecondGaussianResidual c r q 0‖ := by
    apply chartHeatGaussianResidual_rescaled_norm_le _ hε hw x q 0
    simpa only [smul_zero,add_zero] using
      hF (ε^2*r) (mul_pos (sq_pos_of_pos hε) hw) hw1 (x+ε • q) x
  have hU1 : ‖ε^3 • chartHeatLocalizedUnitResidual A H ψ
      (ε^2*(s-r)) (x+ε • p) (x+ε • q)‖ ≤
      C*‖chartHeatSecondGaussianResidual c (s-r) p q‖ := by
    apply chartHeatGaussianResidual_rescaled_norm_le _ hε hv x p q
    exact hU (ε^2*(s-r)) (mul_pos (sq_pos_of_pos hε) hv) hv1 (x+ε • p) (x+ε • q)
  have hU2 : ‖ε^3 • chartHeatLocalizedUnitResidual A H ψ
      (ε^2*r) (x+ε • q) x‖ ≤ C*‖chartHeatSecondGaussianResidual c r q 0‖ := by
    apply chartHeatGaussianResidual_rescaled_norm_le _ hε hw x q 0
    simpa only [smul_zero,add_zero] using
      hU (ε^2*r) (mul_pos (sq_pos_of_pos hε) hw) hw1 (x+ε • q) x
  have hpair :
      ‖(ε^3 • chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ
          (ε^2*(s-r)) (x+ε • p) (x+ε • q)) *
          (ε^3 • chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ
            (ε^2*r) (x+ε • q) x) -
        (ε^3 • chartHeatLocalizedUnitResidual A H ψ
          (ε^2*(s-r)) (x+ε • p) (x+ε • q)) *
          (ε^3 • chartHeatLocalizedUnitResidual A H ψ (ε^2*r) (x+ε • q) x)‖ ≤
      (C*‖chartHeatSecondGaussianResidual c (s-r) p q‖)*
          (C*‖chartHeatSecondGaussianResidual c r q 0‖) +
        (C*‖chartHeatSecondGaussianResidual c (s-r) p q‖)*
          (C*‖chartHeatSecondGaussianResidual c r q 0‖) := by
    calc
      _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := by
        simp only [norm_mul]
        exact add_le_add
          (mul_le_mul hF1 hF2 (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)))
          (mul_le_mul hU1 hU2 (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)))
  rw [chartHeatSecondCutoffCommutatorRescaledDensity, if_pos hr.2,
    chartHeat_second_rescaled_product_difference, norm_mul]
  calc
    _ ≤ (B*‖chartHeatSecondGaussianBase c (1-s) 0 p‖)*
        ((C*‖chartHeatSecondGaussianResidual c (s-r) p q‖)*
            (C*‖chartHeatSecondGaussianResidual c r q 0‖) +
          (C*‖chartHeatSecondGaussianResidual c (s-r) p q‖)*
            (C*‖chartHeatSecondGaussianResidual c r q 0‖)) :=
      mul_le_mul hQs hpair (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))
    _ = _ := by
      simp only [chartHeatSecondGaussianMajorant,measureHeatSecondProduct,if_pos hr.2,norm_mul]
      ring

theorem chartHeatSecondCutoffCommutatorRescaledDensity_nonzero_distance {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) {d ε s r : ℝ} {x : ℂ}
    (hflat : ∀ z ∈ Metric.ball x d, ψ z = 1) (hε : 0 < ε)
    (hr : r ∈ Ioo (0 : ℝ) s) (p q : ℂ)
    (hne : chartHeatSecondCutoffCommutatorRescaledDensity
      A H hA hH hApos hHpos ψ ε x ((s,r),(p,q)) ≠ 0) :
    d ≤ ε*‖p‖ ∨ d ≤ ε*‖q‖ := by
  by_cases hJ1 : chartHeatLocalizedCutoffCommutator A H hA hH hApos hHpos ψ
      (ε^2*(s-r)) (x+ε • p) (x+ε • q) = 0
  · have hJ2 : chartHeatLocalizedCutoffCommutator A H hA hH hApos hHpos ψ
        (ε^2*r) (x+ε • q) x ≠ 0 := by
      intro hzero
      have he1 := sub_eq_zero.mp hJ1
      have he2 := sub_eq_zero.mp hzero
      apply hne
      simp only [chartHeatSecondCutoffCommutatorRescaledDensity,if_pos hr.2,
        he1,he2,sub_self,mul_zero,smul_zero]
    right
    simpa only [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hε] using
      chartHeatLocalizedCutoffCommutator_nonzero_distance A H hA hH hApos hHpos ψ hflat
        (mul_pos (sq_pos_of_pos hε) hr.1) (x+ε • q) x hJ2
  · left
    simpa only [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hε] using
      chartHeatLocalizedCutoffCommutator_nonzero_distance A H hA hH hApos hHpos ψ hflat
        (mul_pos (sq_pos_of_pos hε) (sub_pos.mpr hr.2)) (x+ε • p) (x+ε • q) hJ1

theorem exists_chartHeatSecondCutoffCommutatorRescaledBound {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1) :
    ∃ c > 0, ∃ D ≥ 0, ∀ ε > 0, ε ≤ 1 →
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) s, ∀ x p q : ℂ,
        ‖chartHeatSecondCutoffCommutatorRescaledDensity
          A H hA hH hApos hHpos ψ ε x ((s,r),(p,q))‖ ≤
          D*chartHeatSecondGaussianMajorant c ((s,r),(p,q)) := by
  obtain ⟨c,hc,B,hB,C,hC,hbound⟩ :=
    exists_chartHeatLocalResidualComparisonBounds A H hA hH hApos hHpos ψ hψ
  refine ⟨c,hc,2*B*C^2,by positivity,?_⟩
  intro ε hε hε1 s hs r hr x p q
  exact chartHeatSecondCutoffCommutatorRescaledDensity_norm_le A H hA hH hApos hHpos ψ hB.le hC.le
    (fun t ht ht1 y z => (hbound t ht ht1 y z).1)
    (fun t ht ht1 y z => (hbound t ht ht1 y z).2.2.1)
    (fun t ht ht1 y z => (hbound t ht ht1 y z).2.1) hε hε1 hs hr x p q

end ArithCoh.Archimedean
