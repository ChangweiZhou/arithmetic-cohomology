module

public import RequestProject.Archimedean.HeatKernelResidualProfile

/-! The literal Volterra powers, with profiles proved from spatial integration
and the exact half-power time integral. This file is reconstructed and unchecked. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]

def measureHeatLeftResidual (E : ℝ → X → X → ℂ) : ℕ → ℝ → X → X → ℂ
  | 0 => E
  | n + 1 => measureHeatConvolution μ E (measureHeatLeftResidual E n)

def measureHeatLeftSignedResidual (E : ℝ → X → X → ℂ)
    (n : ℕ) (t : ℝ) (x y : X) : ℂ :=
  (-1 : ℂ) ^ n * measureHeatLeftResidual μ E n t x y

theorem envelope_measureHeatLeftResidual {E : ℝ → X → X → ℂ} {C T : ℝ}
    (hC : 0 ≤ C) (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (n : ℕ) : MeasureHeatKernelEnvelope μ (measureHeatLeftResidual μ E n)
      (heatResidualProfile C n) T := by
  induction n with
  | zero => exact hE
  | succ n ih =>
    change MeasureHeatKernelEnvelope μ
      (measureHeatConvolution μ E (measureHeatLeftResidual μ E n))
      (heatResidualProfile C (n + 1)) T
    refine ⟨measurable_measureHeatConvolution μ hE ih,
      fun t _ _ => heatResidualProfile_nonneg hC (n + 1) t, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht htT x
      exact integrable_measureHeatConvolution_row μ hE ih htT
        (integrableOn_heatResidualProfile_product hC ht n) x
    · intro t ht htT y
      exact integrable_measureHeatConvolution_column μ hE ih htT
        (integrableOn_heatResidualProfile_product hC ht n) y
    · intro t ht htT x
      refine (measureHeatConvolution_row_mass_le μ hE ih htT
        (integrableOn_heatResidualProfile_product hC ht n) x).trans ?_
      refine (integral_heatResidualProfile_product_le hC ht n).trans ?_
      have hp := heatResidualProfile_nonneg hC (n + 1) t
      linarith
    · intro t ht htT y
      refine (measureHeatConvolution_column_mass_le μ hE ih htT
        (integrableOn_heatResidualProfile_product hC ht n) y).trans ?_
      refine (integral_heatResidualProfile_product_le hC ht n).trans ?_
      have hp := heatResidualProfile_nonneg hC (n + 1) t
      linarith
    · intro t ht htT x y
      calc
        _ ≤ (2 / t) * ∫ s in Ioo 0 t,
            heatResidualProfile C 0 (t - s) * heatResidualProfile C n s :=
          norm_measureHeatConvolution_profile_le μ hE ih ht htT
            (integrableOn_heatResidualProfile_product hC ht n) x y
        _ ≤ (2 / t) * (heatResidualProfile C (n + 1) t / 2) :=
          mul_le_mul_of_nonneg_left (integral_heatResidualProfile_product_le hC ht n) (by positivity)
        _ = _ := by ring

theorem envelope_measureHeatLeftSignedResidual {E : ℝ → X → X → ℂ} {C T : ℝ}
    (hC : 0 ≤ C) (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (n : ℕ) : MeasureHeatKernelEnvelope μ (measureHeatLeftSignedResidual μ E n)
      (heatResidualProfile C n) T := by
  have hi := envelope_measureHeatLeftResidual μ hC hE n
  refine ⟨measurable_const.mul hi.measurable, hi.nonneg, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun t ht htT x => (hi.row_integrable t ht htT x).const_mul _
  · exact fun t ht htT y => (hi.column_integrable t ht htT y).const_mul _
  · intro t ht htT x
    simpa only [measureHeatLeftSignedResidual, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul] using hi.row_mass t ht htT x
  · intro t ht htT y
    simpa only [measureHeatLeftSignedResidual, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul] using hi.column_mass t ht htT y
  · intro t ht htT x y
    simpa only [measureHeatLeftSignedResidual, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul] using hi.sup_bound t ht htT x y

end ArithCoh.Archimedean
