module

public import RequestProject.Archimedean.HeatKernelParametrixProfile

/-! Literal correction sums and their right-associated three-term expansion.
The remaining tail is bounded by a genuine square-root power of time. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]

def measureHeatParametrixTail (K E : ℝ → X → X → ℂ)
    (N : ℕ) (t : ℝ) (x y : X) : ℂ :=
  ∑' n : ℕ, measureHeatParametrixTerm μ K E (n + N) t x y

theorem summable_measureHeatParametrixTerm {K E : ℝ → X → X → ℂ} {B C T t : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hK : MeasureHeatKernelEnvelope μ K (fun _ => B) T)
    (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (ht : 0 < t) (htT : t ≤ T) (hsmall : 2 * Real.pi * C * Real.sqrt t < 1)
    (x y : X) : Summable (fun n : ℕ => measureHeatParametrixTerm μ K E n t x y) := by
  apply ((summable_geometric_of_lt_one (by positivity) hsmall).mul_left
    (4 * B * C / Real.sqrt t)).of_norm_bounded
  exact fun n => norm_measureHeatParametrixTerm_le μ hB hC hK hE ht htT n x y

theorem norm_measureHeatParametrixTail_le {K E : ℝ → X → X → ℂ} {B C T t : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hK : MeasureHeatKernelEnvelope μ K (fun _ => B) T)
    (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (N : ℕ) (ht : 0 < t) (htT : t ≤ T)
    (hsmall : 2 * Real.pi * C * Real.sqrt t < 1) (x y : X) :
    ‖measureHeatParametrixTail μ K E N t x y‖ ≤
      (4 * B * C / Real.sqrt t) * (2 * Real.pi * C * Real.sqrt t) ^ N *
        (1 - 2 * Real.pi * C * Real.sqrt t)⁻¹ := by
  apply tsum_of_norm_bounded ((hasSum_geometric_of_lt_one (by positivity) hsmall).mul_left
    ((4 * B * C / Real.sqrt t) * (2 * Real.pi * C * Real.sqrt t) ^ N))
  intro n
  calc
    _ ≤ (4 * B * C / Real.sqrt t) * (2 * Real.pi * C * Real.sqrt t) ^ (n + N) :=
      norm_measureHeatParametrixTerm_le μ hB hC hK hE ht htT (n + N) x y
    _ = _ := by rw [pow_add]; ring

theorem measureHeatParametrixTerm_zero (K E : ℝ → X → X → ℂ) (t : ℝ) (x y : X) :
    measureHeatParametrixTerm μ K E 0 t x y = measureHeatConvolution μ K E t x y := by
  have hz : measureHeatLeftSignedResidual μ E 0 = E := by
    funext s z w
    simp only [measureHeatLeftSignedResidual, measureHeatLeftResidual, pow_zero, one_mul]
  rw [measureHeatParametrixTerm, hz]

theorem measureHeatParametrixTerm_one (K E : ℝ → X → X → ℂ) (t : ℝ) (x y : X) :
    measureHeatParametrixTerm μ K E 1 t x y =
      -measureHeatConvolution μ K (measureHeatConvolution μ E E) t x y := by
  simp only [measureHeatParametrixTerm, measureHeatLeftSignedResidual,
    measureHeatLeftResidual, pow_one, neg_one_mul,
    measureHeatConvolution, spatialKernelCompose, mul_neg, integral_neg]

theorem measureHeatCorrectedKernel_eq_three_sub_tail
    {K E : ℝ → X → X → ℂ} {B C T t : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hK : MeasureHeatKernelEnvelope μ K (fun _ => B) T)
    (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (ht : 0 < t) (htT : t ≤ T) (hsmall : 2 * Real.pi * C * Real.sqrt t < 1)
    (x y : X) :
    measureHeatCorrectedKernel μ K E t x y =
      K t x y - measureHeatConvolution μ K E t x y +
        measureHeatConvolution μ K (measureHeatConvolution μ E E) t x y -
          measureHeatParametrixTail μ K E 2 t x y := by
  have hs := (summable_measureHeatParametrixTerm μ hB hC hK hE ht htT hsmall x y).sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    measureHeatParametrixTerm_zero, measureHeatParametrixTerm_one] at hs
  unfold measureHeatCorrectedKernel measureHeatParametrixTail
  rw [← hs]
  ring

theorem norm_measureHeatParametrixTail_two_le
    {K E : ℝ → X → X → ℂ} {B C T t : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hK : MeasureHeatKernelEnvelope μ K (fun _ => B) T)
    (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (ht : 0 < t) (htT : t ≤ T)
    (hhalf : 2 * Real.pi * C * Real.sqrt t ≤ 1 / 2) (x y : X) :
    ‖measureHeatParametrixTail μ K E 2 t x y‖ ≤
      (32 * Real.pi ^ 2 * B * C ^ 3) * Real.sqrt t := by
  have hsmall : 2 * Real.pi * C * Real.sqrt t < 1 := lt_of_le_of_lt hhalf (by norm_num)
  have hinv : (1 - 2 * Real.pi * C * Real.sqrt t)⁻¹ ≤ 2 := by
    apply (inv_le_iff_one_le_mul₀ (sub_pos.mpr hsmall)).mpr
    linarith
  calc
    _ ≤ (4 * B * C / Real.sqrt t) * (2 * Real.pi * C * Real.sqrt t) ^ 2 *
        (1 - 2 * Real.pi * C * Real.sqrt t)⁻¹ :=
      norm_measureHeatParametrixTail_le μ hB hC hK hE 2 ht htT hsmall x y
    _ ≤ (4 * B * C / Real.sqrt t) * (2 * Real.pi * C * Real.sqrt t) ^ 2 * 2 :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = _ := by field_simp [(Real.sqrt_pos.mpr ht).ne']; ring

end ArithCoh.Archimedean
