module

public import RequestProject.Archimedean.HeatKernelParametrixRemainder
public import RequestProject.Archimedean.HeatKernelSeriesL1

/-! Absolute row and column masses of the genuine correction series.
At tail index zero these bounds vanish at the square-root rate. -/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Archimedean

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]

theorem measureHeatParametrixTail_row_mass
    {K E : ℝ → X → X → ℂ} {B C T t : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hK : MeasureHeatKernelEnvelope μ K (fun _ => B) T)
    (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (N : ℕ) (ht : 0 < t) (htT : t ≤ T)
    (hsmall : 2 * Real.pi * C * Real.sqrt t < 1) (x : X) :
    Integrable (fun y => measureHeatParametrixTail μ K E N t x y) μ ∧
      (∫ y, ‖measureHeatParametrixTail μ K E N t x y‖ ∂μ) ≤
        (2 * B * C * Real.sqrt t) * (2 * Real.pi * C * Real.sqrt t) ^ N *
          (1 - 2 * Real.pi * C * Real.sqrt t)⁻¹ := by
  have hq : 0 ≤ 2 * Real.pi * C * Real.sqrt t := by positivity
  let a : ℕ → ℝ := fun n => ((2 * B * C * Real.sqrt t) *
    (2 * Real.pi * C * Real.sqrt t) ^ N) * (2 * Real.pi * C * Real.sqrt t) ^ n
  have ha : Summable a := (summable_geometric_of_lt_one hq hsmall).mul_left _
  have hb (n : ℕ) : (∫ y, ‖measureHeatParametrixTerm μ K E (n + N) t x y‖ ∂μ) ≤ a n := by
    calc
      _ ≤ (2 * B * C * Real.sqrt t) * (2 * Real.pi * C * Real.sqrt t) ^ (n + N) :=
        (measureHeatParametrixTerm_row_mass μ hB hC hK hE ht htT (n + N) x).2
      _ = a n := by unfold a; rw [pow_add]; ring
  have hp (y : X) : Summable (fun n => measureHeatParametrixTerm μ K E (n + N) t x y) :=
    (summable_measureHeatParametrixTerm μ hB hC hK hE ht htT hsmall x y).comp_injective
      (fun _ _ h => Nat.add_right_cancel h)
  have hm (n : ℕ) : Measurable (fun y => measureHeatParametrixTerm μ K E (n + N) t x y) :=
    (measurable_measureHeatConvolution μ hK
      (envelope_measureHeatLeftSignedResidual μ hC hE (n + N))).comp
        (show Measurable (fun y : X => (t, x, y)) from by fun_prop)
  have h := kernelSeries_integrable_and_mass_le μ
    (fun n y => measureHeatParametrixTerm μ K E (n + N) t x y)
    (a := a) hm
    (fun n => (measureHeatParametrixTerm_row_mass μ hB hC hK hE ht htT (n + N) x).1)
    ha hb hp
  simpa only [measureHeatParametrixTail, a, tsum_mul_left, tsum_geometric_of_lt_one hq hsmall] using h

theorem measureHeatParametrixTail_column_mass
    {K E : ℝ → X → X → ℂ} {B C T t : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hK : MeasureHeatKernelEnvelope μ K (fun _ => B) T)
    (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (N : ℕ) (ht : 0 < t) (htT : t ≤ T)
    (hsmall : 2 * Real.pi * C * Real.sqrt t < 1) (y : X) :
    Integrable (fun x => measureHeatParametrixTail μ K E N t x y) μ ∧
      (∫ x, ‖measureHeatParametrixTail μ K E N t x y‖ ∂μ) ≤
        (2 * B * C * Real.sqrt t) * (2 * Real.pi * C * Real.sqrt t) ^ N *
          (1 - 2 * Real.pi * C * Real.sqrt t)⁻¹ := by
  have hq : 0 ≤ 2 * Real.pi * C * Real.sqrt t := by positivity
  let a : ℕ → ℝ := fun n => ((2 * B * C * Real.sqrt t) *
    (2 * Real.pi * C * Real.sqrt t) ^ N) * (2 * Real.pi * C * Real.sqrt t) ^ n
  have ha : Summable a := (summable_geometric_of_lt_one hq hsmall).mul_left _
  have hb (n : ℕ) : (∫ x, ‖measureHeatParametrixTerm μ K E (n + N) t x y‖ ∂μ) ≤ a n := by
    calc
      _ ≤ (2 * B * C * Real.sqrt t) * (2 * Real.pi * C * Real.sqrt t) ^ (n + N) :=
        (measureHeatParametrixTerm_column_mass μ hB hC hK hE ht htT (n + N) y).2
      _ = a n := by unfold a; rw [pow_add]; ring
  have hp (x : X) : Summable (fun n => measureHeatParametrixTerm μ K E (n + N) t x y) :=
    (summable_measureHeatParametrixTerm μ hB hC hK hE ht htT hsmall x y).comp_injective
      (fun _ _ h => Nat.add_right_cancel h)
  have hm (n : ℕ) : Measurable (fun x => measureHeatParametrixTerm μ K E (n + N) t x y) :=
    (measurable_measureHeatConvolution μ hK
      (envelope_measureHeatLeftSignedResidual μ hC hE (n + N))).comp
        (show Measurable (fun x : X => (t, x, y)) from by fun_prop)
  have h := kernelSeries_integrable_and_mass_le μ
    (fun n x => measureHeatParametrixTerm μ K E (n + N) t x y)
    (a := a) hm
    (fun n => (measureHeatParametrixTerm_column_mass μ hB hC hK hE ht htT (n + N) y).1)
    ha hb hp
  simpa only [measureHeatParametrixTail, a, tsum_mul_left, tsum_geometric_of_lt_one hq hsmall] using h

end ArithCoh.Archimedean
