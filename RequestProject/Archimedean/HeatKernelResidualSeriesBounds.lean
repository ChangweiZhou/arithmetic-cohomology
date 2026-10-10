module

public import RequestProject.Archimedean.HeatKernelResidualPowers
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Reconstructed literal residual sum and geometric pointwise tails. -/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Archimedean

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]

def measureHeatResidualSum (E : ℝ → X → X → ℂ) (t : ℝ) (x y : X) : ℂ :=
  ∑' n : ℕ, measureHeatLeftSignedResidual μ E n t x y

def measureHeatResidualTail (E : ℝ → X → X → ℂ) (N : ℕ) (t : ℝ) (x y : X) : ℂ :=
  ∑' n : ℕ, measureHeatLeftSignedResidual μ E (n + N) t x y

def measureHeatParametrixTerm (K E : ℝ → X → X → ℂ)
    (n : ℕ) (t : ℝ) (x y : X) : ℂ :=
  measureHeatConvolution μ K (measureHeatLeftSignedResidual μ E n) t x y

def measureHeatCorrectedKernel (K E : ℝ → X → X → ℂ) (t : ℝ) (x y : X) : ℂ :=
  K t x y - ∑' n : ℕ, measureHeatParametrixTerm μ K E n t x y

theorem summable_measureHeatLeftSignedResidual {E : ℝ → X → X → ℂ} {C T t : ℝ}
    (hC : 0 ≤ C) (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (ht : 0 < t) (htT : t ≤ T) (hsmall : 2 * Real.pi * C * Real.sqrt t < 1)
    (x y : X) : Summable (fun n : ℕ => measureHeatLeftSignedResidual μ E n t x y) := by
  have hq : 0 ≤ 2 * Real.pi * C * Real.sqrt t := by positivity
  apply ((summable_geometric_of_lt_one hq hsmall).mul_left (C / Real.sqrt t / t)).of_norm_bounded
  intro n
  calc
    _ ≤ heatResidualProfile C n t / t :=
      (envelope_measureHeatLeftSignedResidual μ hC hE n).sup_bound t ht htT x y
    _ = _ := by unfold heatResidualProfile; ring

theorem norm_measureHeatResidualTail_le {E : ℝ → X → X → ℂ} {C T t : ℝ}
    (hC : 0 ≤ C) (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (N : ℕ) (ht : 0 < t) (htT : t ≤ T)
    (hsmall : 2 * Real.pi * C * Real.sqrt t < 1) (x y : X) :
    ‖measureHeatResidualTail μ E N t x y‖ ≤
      (C / Real.sqrt t / t) * (2 * Real.pi * C * Real.sqrt t) ^ N *
        (1 - 2 * Real.pi * C * Real.sqrt t)⁻¹ := by
  have hq : 0 ≤ 2 * Real.pi * C * Real.sqrt t := by positivity
  apply tsum_of_norm_bounded ((hasSum_geometric_of_lt_one hq hsmall).mul_left
    ((C / Real.sqrt t / t) * (2 * Real.pi * C * Real.sqrt t) ^ N))
  intro n
  calc
    _ ≤ heatResidualProfile C (n + N) t / t :=
      (envelope_measureHeatLeftSignedResidual μ hC hE (n + N)).sup_bound t ht htT x y
    _ = _ := by unfold heatResidualProfile; rw [pow_add]; ring

end ArithCoh.Archimedean
