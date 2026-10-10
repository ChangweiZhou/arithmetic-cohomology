module

public import RequestProject.Archimedean.HeatKernelResidualSeriesBounds
public import RequestProject.Archimedean.HeatKernelSeriesL1

/-! Reconstructed L1 row and column tails of the actual Volterra series. -/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Archimedean

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]

theorem measureHeatResidualTail_row_mass {E : ℝ → X → X → ℂ} {C T t : ℝ}
    (hC : 0 ≤ C) (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (N : ℕ) (ht : 0 < t) (htT : t ≤ T)
    (hsmall : 2 * Real.pi * C * Real.sqrt t < 1) (x : X) :
    Integrable (fun y => measureHeatResidualTail μ E N t x y) μ ∧
      (∫ y, ‖measureHeatResidualTail μ E N t x y‖ ∂μ) ≤
        (C / Real.sqrt t) * (2 * Real.pi * C * Real.sqrt t) ^ N *
          (1 - 2 * Real.pi * C * Real.sqrt t)⁻¹ := by
  have hq : 0 ≤ 2 * Real.pi * C * Real.sqrt t := by positivity
  let a : ℕ → ℝ := fun n => ((C / Real.sqrt t) *
    (2 * Real.pi * C * Real.sqrt t) ^ N) * (2 * Real.pi * C * Real.sqrt t) ^ n
  have ha : Summable a := (summable_geometric_of_lt_one hq hsmall).mul_left _
  have hb (n : ℕ) : (∫ y, ‖measureHeatLeftSignedResidual μ E (n + N) t x y‖ ∂μ) ≤ a n := by
    calc
      _ ≤ heatResidualProfile C (n + N) t :=
        (envelope_measureHeatLeftSignedResidual μ hC hE (n + N)).row_mass t ht htT x
      _ = a n := by unfold a heatResidualProfile; rw [pow_add]; ring
  have hp (y : X) : Summable (fun n => measureHeatLeftSignedResidual μ E (n + N) t x y) :=
    (summable_measureHeatLeftSignedResidual μ hC hE ht htT hsmall x y).comp_injective
      (fun _ _ h => Nat.add_right_cancel h)
  have h := kernelSeries_integrable_and_mass_le μ
    (fun n y => measureHeatLeftSignedResidual μ E (n + N) t x y)
    (a := a)
    (fun n => (envelope_measureHeatLeftSignedResidual μ hC hE (n + N)).measurable.comp
      (show Measurable (fun y : X => (t, x, y)) from by fun_prop))
    (fun n => (envelope_measureHeatLeftSignedResidual μ hC hE (n + N)).row_integrable t ht htT x)
    ha hb hp
  simpa only [measureHeatResidualTail, a, tsum_mul_left, tsum_geometric_of_lt_one hq hsmall] using h

theorem measureHeatResidualTail_column_mass {E : ℝ → X → X → ℂ} {C T t : ℝ}
    (hC : 0 ≤ C) (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (N : ℕ) (ht : 0 < t) (htT : t ≤ T)
    (hsmall : 2 * Real.pi * C * Real.sqrt t < 1) (y : X) :
    Integrable (fun x => measureHeatResidualTail μ E N t x y) μ ∧
      (∫ x, ‖measureHeatResidualTail μ E N t x y‖ ∂μ) ≤
        (C / Real.sqrt t) * (2 * Real.pi * C * Real.sqrt t) ^ N *
          (1 - 2 * Real.pi * C * Real.sqrt t)⁻¹ := by
  have hq : 0 ≤ 2 * Real.pi * C * Real.sqrt t := by positivity
  let a : ℕ → ℝ := fun n => ((C / Real.sqrt t) *
    (2 * Real.pi * C * Real.sqrt t) ^ N) * (2 * Real.pi * C * Real.sqrt t) ^ n
  have ha : Summable a := (summable_geometric_of_lt_one hq hsmall).mul_left _
  have hb (n : ℕ) : (∫ x, ‖measureHeatLeftSignedResidual μ E (n + N) t x y‖ ∂μ) ≤ a n := by
    calc
      _ ≤ heatResidualProfile C (n + N) t :=
        (envelope_measureHeatLeftSignedResidual μ hC hE (n + N)).column_mass t ht htT y
      _ = a n := by unfold a heatResidualProfile; rw [pow_add]; ring
  have hp (x : X) : Summable (fun n => measureHeatLeftSignedResidual μ E (n + N) t x y) :=
    (summable_measureHeatLeftSignedResidual μ hC hE ht htT hsmall x y).comp_injective
      (fun _ _ h => Nat.add_right_cancel h)
  have h := kernelSeries_integrable_and_mass_le μ
    (fun n x => measureHeatLeftSignedResidual μ E (n + N) t x y)
    (a := a)
    (fun n => (envelope_measureHeatLeftSignedResidual μ hC hE (n + N)).measurable.comp
      (show Measurable (fun x : X => (t, x, y)) from by fun_prop))
    (fun n => (envelope_measureHeatLeftSignedResidual μ hC hE (n + N)).column_integrable t ht htT y)
    ha hb hp
  simpa only [measureHeatResidualTail, a, tsum_mul_left, tsum_geometric_of_lt_one hq hsmall] using h

end ArithCoh.Archimedean
