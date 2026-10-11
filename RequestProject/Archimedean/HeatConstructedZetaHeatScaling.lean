module

public import RequestProject.Archimedean.HeatConstructedZetaHeatIdentification
public import RequestProject.Archimedean.HeatDerivedSpectralScaling

/-! A determinant scaling theorem for independently indexed actual spectra.
Only a proved positive heat time-scaling identity enters. The auxiliary
multiplied family supplies analytic scaling, while equality of Mellin
transforms identifies it with the other actual spectrum. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace ArithCoh.Archimedean.HeatZetaBridge

variable {ι κ : Type*} {ev : ι → ℝ} {fv : κ → ℝ}

def zeroIndexMulEquiv (ev : ι → ℝ) (r : ℝ) (hr : 0 < r) :
    ZeroIndex (fun i => r * ev i) ≃ ZeroIndex ev where
  toFun i := ⟨i.val, (mul_eq_zero.mp i.property).resolve_left hr.ne'⟩
  invFun i := ⟨i.val, by
    change r * ev i.val = 0
    rw [i.property, mul_zero]⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem positiveHeatFunction_mul (ev : ι → ℝ) (r : ℝ) (hr : 0 < r) (t : ℝ) :
    positiveHeatFunction (fun i => r * ev i) t = positiveHeatFunction ev (t * r) := by
  unfold positiveHeatFunction
  rw [spectralTrace_mul, Nat.card_congr (zeroIndexMulEquiv ev r hr)]

theorem constructedZetaContinuation_deriv_zero_of_heat_scaling
    (S : SpectralControl ev) (T : SpectralControl fv)
    (E : TwoTermExpansion ev) (F : TwoTermExpansion fv)
    (r : ℝ) (hr : 0 < r)
    (hheat : ∀ t : ℝ, 0 < t →
      positiveHeatFunction fv t = positiveHeatFunction ev (t * r)) :
    deriv (constructedZetaContinuation T F).zeta 0 =
      deriv (constructedZetaContinuation S E).zeta 0 -
        (Real.log r : ℂ) * (constructedZetaContinuation S E).zeta 0 := by
  have hident : ∀ t : ℝ, 0 < t →
      positiveHeatFunction fv t = positiveHeatFunction (fun i => r * ev i) t := by
    intro t ht
    rw [hheat t ht, positiveHeatFunction_mul ev r hr t]
  rw [constructedZetaContinuation_deriv_zero_eq_of_positiveHeat
    T (spectralControl_mul S r hr) F (twoTermExpansion_mul E r hr) hident]
  exact constructedZetaContinuation_mul_deriv_zero S E r hr

theorem constructedZetaDeterminant_ratio_of_heat_scaling
    (S : SpectralControl ev) (T : SpectralControl fv)
    (E : TwoTermExpansion ev) (F : TwoTermExpansion fv)
    (r : ℝ) (hr : 0 < r)
    (hheat : ∀ t : ℝ, 0 < t →
      positiveHeatFunction fv t = positiveHeatFunction ev (t * r)) :
    constructedZetaDeterminant T F / constructedZetaDeterminant S E =
      r ^ (E.constantTerm - (Nat.card (ZeroIndex ev) : ℝ)) := by
  have hident : ∀ t : ℝ, 0 < t →
      positiveHeatFunction fv t = positiveHeatFunction (fun i => r * ev i) t := by
    intro t ht
    rw [hheat t ht, positiveHeatFunction_mul ev r hr t]
  rw [constructedZetaDeterminant_eq_of_positiveHeat
    T (spectralControl_mul S r hr) F (twoTermExpansion_mul E r hr) hident]
  exact constructedZetaDeterminant_mul_ratio S E r hr

end ArithCoh.Archimedean.HeatZetaBridge
