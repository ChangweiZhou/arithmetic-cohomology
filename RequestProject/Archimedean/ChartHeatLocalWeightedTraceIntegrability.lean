module

public import RequestProject.Archimedean.ChartHeatLocalCorrectedUnitComparison
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Measurability and absolute integrability of the literal weighted local
trace density. The AH measure factor cancels its actual kernel normalization
on the test-function support; no metric measurability outside the chart is
needed. The corrected-kernel bound comes from its convergent Volterra series. -/

@[expose] public noncomputable section

open TopologicalSpace Set MeasureTheory Filter
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

def chartHeatLocalWeightedTraceDensity {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (ρ : ℂ → ℂ) (t : ℝ) (x : ℂ) : ℂ :=
  ρ x * ((A x*H x : ℝ) : ℂ) * chartHeatLocalCorrectedDiagonal A H hA hH hApos hHpos ψ t x

theorem chartHeatLocalWeightedTraceDensity_eq_kernel {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (ρ : ℂ → ℂ) (hρΩ : Function.support ρ ⊆ Ω) (t : ℝ) (x : ℂ) :
    chartHeatLocalWeightedTraceDensity A H hA hH hApos hHpos ψ ρ t x =
      ρ x * measureHeatCorrectedKernel (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
        (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ) t x x := by
  by_cases hzero : ρ x = 0
  · simp only [chartHeatLocalWeightedTraceDensity,hzero,zero_mul]
  · have hxΩ : x ∈ Ω := hρΩ hzero
    have hw : ((A x*H x : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero (hApos x hxΩ).ne' (hHpos x hxΩ).ne')
    unfold chartHeatLocalWeightedTraceDensity chartHeatLocalCorrectedDiagonal
    calc
      _ = ρ x * (((A x*H x : ℝ) : ℂ) * (((A x*H x : ℝ) : ℂ)⁻¹)) *
          measureHeatCorrectedKernel (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
            (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ) t x x := by ring
      _ = _ := by rw [mul_inv_cancel₀ hw,mul_one]

theorem exists_chartHeatLocalCorrectedRawBounds {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1) :
    ∃ τ > 0, τ ≤ 1 ∧ ∀ t > 0, t ≤ τ →
      Measurable (fun z : ℂ × ℂ =>
        measureHeatCorrectedKernel (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
          (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ) t z.1 z.2) ∧
      ∃ M ≥ 0, ∀ x y : ℂ,
        ‖measureHeatCorrectedKernel (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
          (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ) t x y‖ ≤ M := by
  obtain ⟨B,hB,C,hC,hQ,hU,hF,hJ⟩ :=
    exists_chartHeatLocalResidualComparisonEnvelopes A H hA hH hApos hHpos ψ hψ
  have hE : MeasureHeatKernelEnvelope (volume : Measure ℂ)
      (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ)
      (heatResidualProfile C 0) 1 := by
    have hp : heatResidualProfile C 0 = fun t => C/Real.sqrt t := by
      funext t
      simp only [heatResidualProfile,pow_zero,mul_one]
    rw [hp]
    exact hF
  let d : ℝ := 4*Real.pi*(C+1)
  have hd : 0 < d := by dsimp [d]; positivity
  let τ : ℝ := min 1 ((d⁻¹)^2)
  have hτ : 0 < τ := lt_min zero_lt_one (sq_pos_of_pos (inv_pos.mpr hd))
  refine ⟨τ,hτ,min_le_left _ _,?_⟩
  intro t ht htτ
  have ht1 : t ≤ 1 := htτ.trans (min_le_left _ _)
  have hsqrt : Real.sqrt t ≤ d⁻¹ :=
    (Real.sqrt_le_iff).2 ⟨(inv_pos.mpr hd).le,htτ.trans (min_le_right _ _)⟩
  have hhalf : 2*Real.pi*C*Real.sqrt t ≤ 1/2 := by
    calc
      _ ≤ (2*Real.pi*C)*d⁻¹ := mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = (2*Real.pi*C)/d := by rw [div_eq_mul_inv]
      _ ≤ 1/2 := by
        apply (div_le_iff₀ hd).2
        dsimp [d]
        nlinarith [Real.pi_pos]
  have hsmall : 2*Real.pi*C*Real.sqrt t < 1 := hhalf.trans_lt (by norm_num)
  have hden : 0 < 1-2*Real.pi*C*Real.sqrt t := sub_pos.mpr hsmall
  have hmQ := hQ.measurable.comp
    (show Measurable (fun z : ℂ × ℂ => (t,z.1,z.2)) from by fun_prop)
  have hmTerm (n : ℕ) : Measurable (fun p : ℂ × ℂ =>
      measureHeatParametrixTerm (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
        (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ) n t p.1 p.2) :=
    (measurable_measureHeatConvolution (volume : Measure ℂ) hQ
      (envelope_measureHeatLeftSignedResidual (volume : Measure ℂ) hC hE n)).comp
      (show Measurable (fun p : ℂ × ℂ => (t,p.1,p.2)) from by fun_prop)
  have hmT : Measurable (fun p : ℂ × ℂ =>
      measureHeatParametrixTail (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
        (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ) 0 t p.1 p.2) := by
    apply measurable_of_tendsto_metrizable
      (fun n => Finset.measurable_sum (Finset.range n) (fun k _ => hmTerm k))
    apply tendsto_pi_nhds.mpr
    intro p
    have hs := summable_measureHeatParametrixTerm (volume : Measure ℂ)
      hB hC hQ hE ht ht1 hsmall p.1 p.2
    simpa only [measureHeatParametrixTail,Nat.add_zero] using hs.hasSum.tendsto_sum_nat
  refine ⟨?_,B/t+(4*B*C/Real.sqrt t)*(1-2*Real.pi*C*Real.sqrt t)⁻¹,by positivity,?_⟩
  · simpa only [measureHeatCorrectedKernel,measureHeatParametrixTail,Nat.add_zero] using hmQ.sub hmT
  · intro x y
    have hb := norm_measureHeatParametrixTail_le (volume : Measure ℂ)
      hB hC hQ hE 0 ht ht1 hsmall x y
    have hnorm := (norm_sub_le
      (chartHeatLocalizedFirstKernel A ψ t x y)
      (measureHeatParametrixTail (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
        (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ) 0 t x y)).trans
      (add_le_add (hQ.sup_bound t ht ht1 x y) hb)
    simpa only [measureHeatCorrectedKernel,measureHeatParametrixTail,Nat.add_zero,pow_zero,mul_one] using hnorm

theorem exists_chartHeatLocalWeightedTraceIntegrability {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1) :
    ∃ τ > 0, τ ≤ 1 ∧ ∀ ρ : ℂ → ℂ,
      Continuous ρ → HasCompactSupport ρ → Function.support ρ ⊆ Ω →
      ∀ t > 0, t ≤ τ →
        Measurable (chartHeatLocalWeightedTraceDensity A H hA hH hApos hHpos ψ ρ t) ∧
        Integrable (chartHeatLocalWeightedTraceDensity A H hA hH hApos hHpos ψ ρ t)
          (volume : Measure ℂ) := by
  obtain ⟨τ,hτ,hτ1,hraw⟩ := exists_chartHeatLocalCorrectedRawBounds A H hA hH hApos hHpos ψ hψ
  refine ⟨τ,hτ,hτ1,?_⟩
  intro ρ hρ hρcompact hρΩ t ht htτ
  obtain ⟨hm,M,hM,hbound⟩ := hraw t ht htτ
  have hdiag := hm.comp (show Measurable (fun x : ℂ => (x,x)) from by fun_prop)
  have he : chartHeatLocalWeightedTraceDensity A H hA hH hApos hHpos ψ ρ t =
      fun x => ρ x * measureHeatCorrectedKernel (volume : Measure ℂ)
        (chartHeatLocalizedFirstKernel A ψ)
        (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ) t x x := by
    funext x
    exact chartHeatLocalWeightedTraceDensity_eq_kernel A H hA hH hApos hHpos ψ ρ hρΩ t x
  rw [he]
  refine ⟨hρ.measurable.mul hdiag,?_⟩
  exact (hρ.integrable_of_hasCompactSupport hρcompact).mul_bdd hdiag.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hbound x x)

end ArithCoh.Archimedean
