module

public import RequestProject.Jorgenson.Degeneration.FayScalarCircleFamily

/-! # Holomorphic dependence of actual circle integrals

Joint continuity on a fixed circle and scalar holomorphy imply holomorphy of
the contour integral. The proof uses the compact circle Banach space and the
actual bounded angular integral, with no derivative bounds as hypotheses.
-/

@[expose] public noncomputable section

open Set Topology Complex
open scoped BoundedContinuousFunction

namespace ArithCoh.Jorgenson.Degeneration.Fay

def circleDerivative (ρ : ℝ) : AngularFunctions :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t => circleMap 0 ρ t * I)
    ((continuous_circleMap 0 ρ).mul continuous_const) |ρ|
    (fun t => by simp [norm_circleMap_zero])

@[simp] theorem circleDerivative_apply (ρ : ℝ) (t : ℝ) :
    circleDerivative ρ t = circleMap 0 ρ t * I := rfl

theorem circleIntegral_eq_weighted (H : ℂ → ℂ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    {U : Set ℂ} (hH : ContinuousOn (Function.uncurry H) (U ×ˢ Metric.sphere 0 ρ))
    {z : ℂ} (hz : z ∈ U) :
    (∮ ζ in C(0, ρ), H z ζ) =
      weightedIntegralCLM (circleDerivative ρ) (angularKernelFamily H ρ hρ z) := by
  unfold circleIntegral
  rw [weightedIntegralCLM_apply]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [(hasDerivAt_circleMap 0 ρ t).deriv,
    angularKernelFamily_apply H ρ hρ hH hz, circleDerivative_apply]
  rfl

theorem circleIntegral_holomorphic (H : ℂ → ℂ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    {U : Set ℂ} (hU : IsOpen U)
    (hH : ContinuousOn (Function.uncurry H) (U ×ˢ Metric.sphere 0 ρ))
    (hs : ∀ w ∈ Metric.sphere (0 : ℂ) ρ, DifferentiableOn ℂ (fun z => H z w) U) :
    DifferentiableOn ℂ (fun z => ∮ ζ in C(0, ρ), H z ζ) U := by
  have hd := (weightedIntegralCLM (circleDerivative ρ)).differentiable.comp_differentiableOn
    (angularKernelFamily_holomorphic H ρ hρ hU hH hs)
  apply hd.congr
  intro z hz
  exact circleIntegral_eq_weighted H ρ hρ hH hz

end ArithCoh.Jorgenson.Degeneration.Fay
