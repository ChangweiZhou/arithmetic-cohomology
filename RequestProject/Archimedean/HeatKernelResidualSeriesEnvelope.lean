module

public import RequestProject.Archimedean.HeatKernelResidualSchur

/-! Joint measurability and the half-power envelope of the actual residual
series on a proved convergence interval. The time restriction only discards
times outside that interval; all positive-time values inside it are literal. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter

namespace ArithCoh.Archimedean

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]

def measureHeatResidualSumLocal (E : ℝ → X → X → ℂ) (τ : ℝ)
    (t : ℝ) (x y : X) : ℂ :=
  if t ∈ Ioc 0 τ then measureHeatResidualSum μ E t x y else 0

@[simp] theorem measureHeatResidualSumLocal_eq (E : ℝ → X → X → ℂ) (τ t : ℝ)
    (ht : 0 < t) (htτ : t ≤ τ) (x y : X) :
    measureHeatResidualSumLocal μ E τ t x y = measureHeatResidualSum μ E t x y :=
  if_pos ⟨ht, htτ⟩

variable {E : ℝ → X → X → ℂ} {C T τ : ℝ}
  (hC : 0 ≤ C) (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
  (hτT : τ ≤ T) (hhalf : 2 * Real.pi * C * Real.sqrt τ ≤ 1 / 2)

include hC hE hτT hhalf in
theorem measurable_measureHeatResidualSumLocal :
    Measurable (fun p : ℝ × X × X => measureHeatResidualSumLocal μ E τ p.1 p.2.1 p.2.2) := by
  let F (n : ℕ) (p : ℝ × X × X) : ℂ :=
    if p.1 ∈ Ioc 0 τ then measureHeatLeftSignedResidual μ E n p.1 p.2.1 p.2.2 else 0
  have hm (n : ℕ) : Measurable (F n) := by
    exact (envelope_measureHeatLeftSignedResidual μ hC hE n).measurable.piecewise
      (measurableSet_Ioc.preimage measurable_fst) measurable_const
  apply measurable_of_tendsto_metrizable
    (fun n => Finset.measurable_sum (Finset.range n) (fun k _ => hm k))
  apply tendsto_pi_nhds.mpr
  intro p
  by_cases hp : p.1 ∈ Ioc 0 τ
  · have hq : 2 * Real.pi * C * Real.sqrt p.1 < 1 := by
      have hle := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hp.2)
        (show 0 ≤ 2 * Real.pi * C by positivity)
      exact lt_of_le_of_lt (hle.trans hhalf) (by norm_num)
    simpa only [F, if_pos hp, measureHeatResidualSumLocal] using
      (summable_measureHeatLeftSignedResidual μ hC hE hp.1 (hp.2.trans hτT) hq p.2.1 p.2.2).hasSum.tendsto_sum_nat
  · simp only [F, if_neg hp, Finset.sum_const_zero, measureHeatResidualSumLocal]
    exact tendsto_const_nhds

include hC hE hτT hhalf in
/-- Every mass and supremum bound is obtained from the convergent series. -/
theorem envelope_measureHeatResidualSumLocal :
    MeasureHeatKernelEnvelope μ (measureHeatResidualSumLocal μ E τ)
      (fun t => 2 * C / Real.sqrt t) τ := by
  have hsmall (t : ℝ) (htτ : t ≤ τ) : 2 * Real.pi * C * Real.sqrt t < 1 := by
    have hle := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htτ)
      (show 0 ≤ 2 * Real.pi * C by positivity)
    exact lt_of_le_of_lt (hle.trans hhalf) (by norm_num)
  have hhalft (t : ℝ) (htτ : t ≤ τ) : 2 * Real.pi * C * Real.sqrt t ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htτ) (by positivity)).trans hhalf
  have hinv (t : ℝ) (htτ : t ≤ τ) : (1 - 2 * Real.pi * C * Real.sqrt t)⁻¹ ≤ 2 := by
    apply (inv_le_iff_one_le_mul₀ (sub_pos.mpr (hsmall t htτ))).mpr
    have hh := hhalft t htτ
    linarith
  refine
    { measurable := measurable_measureHeatResidualSumLocal μ hC hE hτT hhalf
      nonneg := fun _ _ _ => by positivity
      row_integrable := ?_
      column_integrable := ?_
      row_mass := ?_
      column_mass := ?_
      sup_bound := ?_ }
  · intro t ht htτ x
    change Integrable (fun y => measureHeatResidualSumLocal μ E τ t x y) μ
    have h := (measureHeatResidualTail_row_mass μ hC hE 0 ht (htτ.trans hτT) (hsmall t htτ) x).1
    change Integrable (fun y => measureHeatResidualTail μ E 0 t x y) μ at h
    simpa only [measureHeatResidualSumLocal, if_pos (show t ∈ Ioc 0 τ from ⟨ht, htτ⟩),
      measureHeatResidualTail, measureHeatResidualSum, Nat.add_zero] using
      h
  · intro t ht htτ y
    simpa only [measureHeatResidualSumLocal, if_pos (show t ∈ Ioc 0 τ from ⟨ht, htτ⟩),
      measureHeatResidualTail, measureHeatResidualSum, Nat.add_zero] using
      (measureHeatResidualTail_column_mass μ hC hE 0 ht (htτ.trans hτT) (hsmall t htτ) y).1
  · intro t ht htτ x
    have h := (measureHeatResidualSchurKernel μ hC hE ht (htτ.trans hτT) (hsmall t htτ)).row_bound x
    have hm := measureHeatResidualSchurKernel_mass_le μ hC hE ht (htτ.trans hτT)
      (hsmall t htτ) (hhalft t htτ)
    simpa only [measureHeatResidualSumLocal, if_pos (show t ∈ Ioc 0 τ from ⟨ht, htτ⟩),
      measureHeatResidualSchurKernel_kernel] using h.trans hm
  · intro t ht htτ y
    have h := (measureHeatResidualSchurKernel μ hC hE ht (htτ.trans hτT) (hsmall t htτ)).column_bound y
    have hm := measureHeatResidualSchurKernel_mass_le μ hC hE ht (htτ.trans hτT)
      (hsmall t htτ) (hhalft t htτ)
    simpa only [measureHeatResidualSumLocal, if_pos (show t ∈ Ioc 0 τ from ⟨ht, htτ⟩),
      measureHeatResidualSchurKernel_kernel] using h.trans hm
  · intro t ht htτ x y
    rw [measureHeatResidualSumLocal_eq μ E τ t ht htτ]
    have hb := norm_measureHeatResidualTail_le μ hC hE 0 ht (htτ.trans hτT) (hsmall t htτ) x y
    simp only [measureHeatResidualTail, Nat.add_zero, pow_zero, mul_one] at hb
    calc
      _ ≤ (C / Real.sqrt t / t) * (1 - 2 * Real.pi * C * Real.sqrt t)⁻¹ := hb
      _ ≤ (C / Real.sqrt t / t) * 2 := mul_le_mul_of_nonneg_left (hinv t htτ) (by positivity)
      _ = _ := by ring

end ArithCoh.Archimedean
