module

public import RequestProject.Jorgenson.Degeneration.FayRegularKernelSewing
public import RequestProject.Jorgenson.Degeneration.FaySewnExterior
public import RequestProject.Jorgenson.Degeneration.PlumbingLaurentDifferential

/-! # Local neck matching for the actual sewn exterior differential

The fixed third-kind kernel's regularized principal part produces the reflected
tail. Combining this with the proved regular-kernel equation gives the Laurent
neck coefficient in each marked exterior chart.
-/

@[expose] public noncomputable section

open Complex

namespace ArithCoh.Jorgenson.Degeneration.Fay

open Differentials Plumbing ArithCoh.Jorgenson.Surface

theorem weightedIntegral_comm (m f : AngularFunctions) :
    weightedIntegralCLM m f = weightedIntegralCLM f m := by
  apply intervalIntegral.integral_congr
  intro t ht
  exact mul_comm _ _

theorem integrated_regularizedPrincipal (k h : AngularFunctions) (a : CoeffSpace)
    (j : Fin 2) (τ z : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hτ : ‖τ‖ < ρ) (hz : ρ < ‖z‖)
    (hk : ∀ t, (z - circleMap 0 ρ t)⁻¹ - z⁻¹ = h t - k t) :
    weightedIntegralCLM (angularWeight a j τ hρ hτ) k =
      weightedIntegralCLM (angularWeight a j τ hρ hτ) h -
        (τ / z ^ 2) * coefficientFunction a j (τ / z) := by
  have hp := regularizedPrincipal_correction (h - k) a j τ z ρ hρ hτ hz hk
  rw [weightedIntegral_comm, map_sub] at hp
  linear_combination -hp

universe u
variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}

theorem sewnExterior_firstBranch (ω₀ : Differential S ℂ)
    (κ : Fin 2 → Differential S AngularFunctions)
    (f₀ : Fin 2 → ℂ → ℂ) (h : Fin 2 → Fin 2 → ℂ → AngularFunctions)
    (a : CoeffSpace) (τ : Parameter) (ρ : ℝ) (hρ : 0 < ρ) (hτ : ‖τ.value‖ < ρ)
    (i : S.ι) (r z : ℂ) (hz : ρ < ‖z‖)
    (hseed : coefficient ω₀ i z = r / z + f₀ 0 z)
    (hself : coefficient (κ 0) i z = h 0 0 z)
    (hother : ∀ t, (z - circleMap 0 ρ t)⁻¹ - z⁻¹ = h 0 1 z t - coefficient (κ 1) i z t)
    (hregular : regularKernelTail f₀ h a τ.value ρ hρ hτ 0 z = coefficientFunction a 0 z) :
    coefficient (sewnExterior ω₀ κ a τ.value ρ hρ hτ) i z =
      sewnDifferential τ r (coefficientFunction a 0) (coefficientFunction a 1) z := by
  have hp := integrated_regularizedPrincipal (coefficient (κ 1) i z) (h 0 1 z)
    a 1 τ.value z ρ hρ hτ hz hother
  change coefficient ω₀ i z +
    (weightedIntegralCLM (angularWeight a 0 τ.value hρ hτ) (coefficient (κ 0) i z) +
      weightedIntegralCLM (angularWeight a 1 τ.value hρ hτ) (coefficient (κ 1) i z)) = _
  rw [hseed, hself, hp]
  unfold sewnDifferential neckSwap
  unfold regularKernelTail at hregular
  linear_combination hregular

theorem sewnExterior_secondBranch (ω₀ : Differential S ℂ)
    (κ : Fin 2 → Differential S AngularFunctions)
    (f₀ : Fin 2 → ℂ → ℂ) (h : Fin 2 → Fin 2 → ℂ → AngularFunctions)
    (a : CoeffSpace) (τ : Parameter) (ρ : ℝ) (hρ : 0 < ρ) (hτ : ‖τ.value‖ < ρ)
    (i : S.ι) (r z : ℂ) (hz : ρ < ‖z‖)
    (hseed : coefficient ω₀ i z = -r / z + f₀ 1 z)
    (hself : coefficient (κ 1) i z = h 1 1 z)
    (hother : ∀ t, (z - circleMap 0 ρ t)⁻¹ - z⁻¹ = h 1 0 z t - coefficient (κ 0) i z t)
    (hregular : regularKernelTail f₀ h a τ.value ρ hρ hτ 1 z = coefficientFunction a 1 z) :
    coefficient (sewnExterior ω₀ κ a τ.value ρ hρ hτ) i z =
      sewnDifferential τ (-r) (coefficientFunction a 1) (coefficientFunction a 0) z := by
  have hp := integrated_regularizedPrincipal (coefficient (κ 0) i z) (h 1 0 z)
    a 0 τ.value z ρ hρ hτ hz hother
  change coefficient ω₀ i z +
    (weightedIntegralCLM (angularWeight a 0 τ.value hρ hτ) (coefficient (κ 0) i z) +
      weightedIntegralCLM (angularWeight a 1 τ.value hρ hτ) (coefficient (κ 1) i z)) = _
  rw [hseed, hself, hp]
  unfold sewnDifferential neckSwap
  unfold regularKernelTail at hregular
  linear_combination hregular

end ArithCoh.Jorgenson.Degeneration.Fay
