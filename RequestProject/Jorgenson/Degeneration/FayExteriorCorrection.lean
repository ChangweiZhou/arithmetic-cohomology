module

public import RequestProject.Jorgenson.Degeneration.FayContourFunctional

/-! # Actual holomorphic exterior corrections

A fixed Banach-valued third-kind kernel is integrated against angular weights.
The result is a global differential, preserves zero A-periods, and has explicit
first-order bounds when the sewing weights are first order in the parameter.
No existence of the fixed kernel or matching to the plumbing neck is asserted.
-/

@[expose] public noncomputable section

open Set

namespace ArithCoh.Jorgenson.Degeneration.Fay

open ArithCoh.Jorgenson.Surface Differentials

universe u
variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}

def exteriorCorrection (κ : Differential S AngularFunctions) (m : AngularFunctions) :
    Differential S ℂ := Differentials.map (weightedIntegralCLM m) κ

@[simp] theorem exteriorCorrection_coefficient (κ : Differential S AngularFunctions)
    (m : AngularFunctions) (i : S.ι) (z : ℂ) :
    coefficient (exteriorCorrection κ m) i z =
      ∫ t in (0 : ℝ)..(2 * Real.pi), m t * coefficient κ i z t := rfl

theorem exteriorCorrection_bound (κ : Differential S AngularFunctions)
    (m : AngularFunctions) (i : S.ι) (z : ℂ) :
    ‖coefficient (exteriorCorrection κ m) i z‖ ≤
      (2 * Real.pi * ‖m‖) * ‖coefficient κ i z‖ :=
  weightedIntegral_bound m (coefficient κ i z)

theorem exteriorCorrection_first_order (κ : Differential S AngularFunctions)
    (m : AngularFunctions) (i : S.ι) (z τ : ℂ) {C B : ℝ}
    (hC : 0 ≤ C) (hm : ‖m‖ ≤ C * ‖τ‖) (hκ : ‖coefficient κ i z‖ ≤ B) :
    ‖coefficient (exteriorCorrection κ m) i z‖ ≤ (2 * Real.pi * C * B) * ‖τ‖ := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hκ
  calc
    _ ≤ (2 * Real.pi * ‖m‖) * ‖coefficient κ i z‖ := exteriorCorrection_bound κ m i z
    _ ≤ (2 * Real.pi * (C * ‖τ‖)) * B :=
      mul_le_mul (mul_le_mul_of_nonneg_left hm (by positivity)) hκ
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem exteriorCorrection_period (κ : Differential S AngularFunctions)
    (m : AngularFunctions) (i : S.ι) (γ : ℝ → ℂ)
    (hint : IntervalIntegrable
      (fun t => deriv γ t • coefficient κ i (γ t)) MeasureTheory.volume 0 1) :
    period (exteriorCorrection κ m) i γ = weightedIntegralCLM m (period κ i γ) :=
  period_map _ κ i γ hint

theorem exteriorCorrection_zero_period (κ : Differential S AngularFunctions)
    (m : AngularFunctions) (i : S.ι) (γ : ℝ → ℂ)
    (hint : IntervalIntegrable
      (fun t => deriv γ t • coefficient κ i (γ t)) MeasureTheory.volume 0 1)
    (hzero : period κ i γ = 0) : period (exteriorCorrection κ m) i γ = 0 :=
  period_map_eq_zero _ κ i γ hint hzero

end ArithCoh.Jorgenson.Degeneration.Fay
