module

public import RequestProject.Jorgenson.Degeneration.FayContourCoefficients

/-! # Sewing the actual fixed-surface exterior differential

Starting from fixed normalized kernel differentials, the two branch corrections
produce a genuine global holomorphic exterior differential. Its old periods are
preserved. Matching to the neck and constructing the global symplectic marking
remain separate geometric steps.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.Degeneration.Fay

open Differentials ArithCoh.Jorgenson.Surface

universe u
variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}

def sewnExterior (ω₀ : Differential S ℂ) (κ : Fin 2 → Differential S AngularFunctions)
    (a : CoeffSpace) (τ : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hτ : ‖τ‖ < ρ) : Differential S ℂ :=
  ω₀ + (exteriorCorrection (κ 0) (angularWeight a 0 τ hρ hτ) +
    exteriorCorrection (κ 1) (angularWeight a 1 τ hρ hτ))

theorem sewnExterior_first_order (ω₀ : Differential S ℂ)
    (κ : Fin 2 → Differential S AngularFunctions) (a : CoeffSpace) (τ : ℂ)
    (ρ : ℝ) (hρ : 0 < ρ) (hτ : ‖τ‖ < ρ) (hsmall : ‖τ‖ ≤ ρ / 2)
    (i : S.ι) (z : ℂ) :
    ‖coefficient (sewnExterior ω₀ κ a τ ρ hρ hτ) i z - coefficient ω₀ i z‖ ≤
      (2 * Real.pi * (‖a‖ / (Real.pi * ρ)) *
        (‖coefficient (κ 0) i z‖ + ‖coefficient (κ 1) i z‖)) * ‖τ‖ := by
  have hC : 0 ≤ ‖a‖ / (Real.pi * ρ) := by positivity
  have h0 := exteriorCorrection_first_order (κ 0) (angularWeight a 0 τ hρ hτ) i z τ
    hC (angularWeight_norm_linear a 0 τ hρ hτ hsmall) (le_refl ‖coefficient (κ 0) i z‖)
  have h1 := exteriorCorrection_first_order (κ 1) (angularWeight a 1 τ hρ hτ) i z τ
    hC (angularWeight_norm_linear a 1 τ hρ hτ hsmall) (le_refl ‖coefficient (κ 1) i z‖)
  simp only [sewnExterior, coefficient_add, add_sub_cancel_left]
  apply (norm_add_le _ _).trans
  convert add_le_add h0 h1 using 1; ring

theorem sewnExterior_period (ω₀ : Differential S ℂ)
    (κ : Fin 2 → Differential S AngularFunctions) (a : CoeffSpace) (τ : ℂ)
    (ρ : ℝ) (hρ : 0 < ρ) (hτ : ‖τ‖ < ρ) (i : S.ι) (γ : ℝ → ℂ)
    (hω : IntervalIntegrable (fun t => deriv γ t • coefficient ω₀ i (γ t))
      MeasureTheory.volume 0 1)
    (hκ : ∀ j, IntervalIntegrable (fun t => deriv γ t • coefficient (κ j) i (γ t))
      MeasureTheory.volume 0 1)
    (hzero : ∀ j, period (κ j) i γ = 0) :
    period (sewnExterior ω₀ κ a τ ρ hρ hτ) i γ = period ω₀ i γ := by
  have hi (j : Fin 2) : IntervalIntegrable
      (fun t => deriv γ t • coefficient
        (exteriorCorrection (κ j) (angularWeight a j τ hρ hτ)) i (γ t))
      MeasureTheory.volume 0 1 := periodIntegrable_map
    (weightedIntegralCLM (angularWeight a j τ hρ hτ)) (κ j) i γ (hκ j)
  have hz (j : Fin 2) := exteriorCorrection_zero_period (κ j)
    (angularWeight a j τ hρ hτ) i γ (hκ j) (hzero j)
  unfold sewnExterior
  rw [period_add _ _ i γ hω (by
    simpa only [coefficient_add, smul_add] using (hi 0).add (hi 1))]
  rw [period_add _ _ i γ (hi 0) (hi 1), hz 0, hz 1, add_zero, add_zero]

end ArithCoh.Jorgenson.Degeneration.Fay
