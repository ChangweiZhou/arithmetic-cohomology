module

public import RequestProject.Archimedean.ChartCompactSourceFrozenScalarDerivative
public import Mathlib.MeasureTheory.Integral.Prod

/-! New actual compact-source Fubini producer, 2026-10-10.
Absolute product integrability is derived from the original compact factors
and a constructed smooth metric extension. This justifies either spatial
order for the literal heat pairing and its positive-time derivative. -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

private theorem integrable_compactFactors_mul {w g : ℂ → ℂ} {k : ℂ × ℂ → ℂ}
    (hw : Continuous w) (hg : Continuous g) (hk : Continuous k)
    (hwc : HasCompactSupport w) (hgc : HasCompactSupport g) :
    Integrable (fun p : ℂ × ℂ => (w p.1 * g p.2) * k p) := by
  let S : Set (ℂ × ℂ) := (tsupport w) ×ˢ (tsupport g)
  have hS : IsCompact S := hwc.prod hgc
  have hs : Function.support (fun p : ℂ × ℂ => (w p.1 * g p.2) * k p) ⊆ S := by
    intro p hp
    constructor
    · by_contra hnot
      have hz : w p.1 = 0 := image_eq_zero_of_notMem_tsupport hnot
      exact (Function.mem_support.mp hp) (by simp only [hz, zero_mul])
    · by_contra hnot
      have hz : g p.2 = 0 := image_eq_zero_of_notMem_tsupport hnot
      exact (Function.mem_support.mp hp) (by simp only [hz, mul_zero, zero_mul])
  have hc : Continuous (fun p : ℂ × ℂ => (w p.1 * g p.2) * k p) :=
    ((hw.comp continuous_fst).mul (hg.comp continuous_snd)).mul hk
  exact (integrableOn_iff_integrable_of_support_subset hs).mp
    (hc.continuousOn.integrableOn_compact hS)

variable {Ω : Opens ℂ} {A : ℂ → ℝ} {f w : ℂ → ℂ}
  (hA : ContDiffOn ℝ ∞ A Ω) (hApos : ∀ x ∈ Ω, 0 < A x)
  (hf : ContDiffOn ℝ ∞ f Ω) (hw : Continuous w) (hwc : HasCompactSupport w)
  (χ : 𝓓(Ω, ℂ)) (t : ℝ)

include hA hApos hf hw hwc

/-- Honest absolute integrability of the original scalar heat density. -/
theorem integrable_chartCompactSourceFrozenScalarDensity :
    Integrable (fun p : ℂ × ℂ => (w p.1 * (χ p.2 * f p.2)) *
      (chartFrozenHeatGaussian (A p.2) t (p.1-p.2) : ℂ)) := by
  obtain ⟨F, hFd, hF, _, α, hα, β, hb⟩ :=
    exists_chartCompactPositiveMetricExtension hA hApos
      χ.hasCompactSupport χ.tsupport_subset
  have hFc : Continuous F := hFd.continuous
  have hk : Continuous (fun p : ℂ × ℂ =>
      (chartFrozenHeatGaussian (F p.2) t (p.1-p.2) : ℂ)) := by
    unfold chartFrozenHeatGaussian
    fun_prop
  have hi := integrable_compactFactors_mul hw
    (chartCutoffSection_contDiff χ hf).continuous hk hwc χ.hasCompactSupport.mul_right
  apply hi.congr
  exact Filter.Eventually.of_forall fun p => by
    dsimp only
    by_cases hy : χ p.2 = 0
    · simp only [hy, zero_mul, mul_zero]
    · rw [hF p.2 (subset_tsupport _ (Function.mem_support.mpr hy))]

/-- Honest absolute integrability of the literal time-derivative density. -/
theorem integrable_chartCompactSourceFrozenScalarTimeDensity :
    Integrable (fun p : ℂ × ℂ => (w p.1 * (χ p.2 * f p.2)) *
      ((chartFrozenHeatGaussian (A p.2) t (p.1-p.2) *
        (-1/t + A p.2 * ‖p.1-p.2‖^2/t^2) : ℝ) : ℂ)) := by
  obtain ⟨F, hFd, hF, _, α, hα, β, hb⟩ :=
    exists_chartCompactPositiveMetricExtension hA hApos
      χ.hasCompactSupport χ.tsupport_subset
  have hFc : Continuous F := hFd.continuous
  have hk : Continuous (fun p : ℂ × ℂ =>
      ((chartFrozenHeatGaussian (F p.2) t (p.1-p.2) *
        (-1/t + F p.2 * ‖p.1-p.2‖^2/t^2) : ℝ) : ℂ)) := by
    unfold chartFrozenHeatGaussian
    fun_prop
  have hi := integrable_compactFactors_mul hw
    (chartCutoffSection_contDiff χ hf).continuous hk hwc χ.hasCompactSupport.mul_right
  apply hi.congr
  exact Filter.Eventually.of_forall fun p => by
    dsimp only
    by_cases hy : χ p.2 = 0
    · simp only [hy, zero_mul, mul_zero]
    · rw [hF p.2 (subset_tsupport _ (Function.mem_support.mpr hy))]

theorem chartCompactSourceFrozenScalarIntegral_eq_source_integral :
    chartFrozenCompactScalarIntegral A w (fun y => χ y * f y) t =
      ∫ y : ℂ, ∫ x : ℂ, (w x * (χ y * f y)) *
        (chartFrozenHeatGaussian (A y) t (x-y) : ℂ) :=
  integral_prod_symm _
    (integrable_chartCompactSourceFrozenScalarDensity hA hApos hf hw hwc χ t)

theorem chartCompactSourceFrozenScalarTimeIntegral_eq_source_integral :
    (∫ p : ℂ × ℂ, (w p.1 * (χ p.2 * f p.2)) *
      ((chartFrozenHeatGaussian (A p.2) t (p.1-p.2) *
        (-1/t + A p.2 * ‖p.1-p.2‖^2/t^2) : ℝ) : ℂ)) =
      ∫ y : ℂ, ∫ x : ℂ, (w x * (χ y * f y)) *
        ((chartFrozenHeatGaussian (A y) t (x-y) *
          (-1/t + A y * ‖x-y‖^2/t^2) : ℝ) : ℂ) :=
  integral_prod_symm _
    (integrable_chartCompactSourceFrozenScalarTimeDensity hA hApos hf hw hwc χ t)

end ArithCoh.Archimedean
