module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Left-range projection propagates through an actual Bochner convolution
and the Volterra identity Φ=E−E*Φ. No right-invariance E P=E or ambient
identity assertion about P is assumed. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter

namespace ArithCoh.Archimedean

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

local instance volterraProjectionRealSpace : NormedSpace ℝ X :=
  NormedSpace.restrictScalars ℝ ℂ X

theorem projected_timeConvolution
    (P : X →L[ℂ] X) (E F : ℝ → X →L[ℂ] X) (t : ℝ) (u : X)
    (hPE : ∀ τ, 0 < τ → ∀ w : X, P (E τ w) = E τ w)
    (hint : IntegrableOn (fun s => E (t - s) (F s u)) (Ioo 0 t)) :
    P (∫ s in Ioo 0 t, E (t - s) (F s u)) =
      ∫ s in Ioo 0 t, E (t - s) (F s u) := by
  rw [← P.integral_comp_comm hint]
  apply integral_congr_ae
  exact ae_restrict_of_forall_mem measurableSet_Ioo
    (fun s hs => hPE (t - s) (sub_pos.mpr hs.2) (F s u))

theorem projected_volterra_solution_apply
    (P : X →L[ℂ] X) (E Φ : ℝ → X →L[ℂ] X) {t : ℝ} (ht : 0 < t) (u : X)
    (hPE : ∀ τ, 0 < τ → ∀ w : X, P (E τ w) = E τ w)
    (hint : IntegrableOn (fun s => E (t - s) (Φ s u)) (Ioo 0 t))
    (hΦ : Φ t u = E t u - ∫ s in Ioo 0 t, E (t - s) (Φ s u)) :
    P (Φ t u) = Φ t u := by
  calc
    P (Φ t u) = P (E t u - ∫ s in Ioo 0 t, E (t - s) (Φ s u)) := congrArg P hΦ
    _ = E t u - ∫ s in Ioo 0 t, E (t - s) (Φ s u) := by
      rw [map_sub, hPE t ht u, projected_timeConvolution P E Φ t u hPE hint]
    _ = Φ t u := hΦ.symm

theorem projected_volterra_solution
    (P : X →L[ℂ] X) (E Φ : ℝ → X →L[ℂ] X) {t : ℝ} (ht : 0 < t)
    (hPE : ∀ τ, 0 < τ → P.comp (E τ) = E τ)
    (hint : ∀ u : X, IntegrableOn (fun s => E (t - s) (Φ s u)) (Ioo 0 t))
    (hΦ : ∀ u : X, Φ t u = E t u - ∫ s in Ioo 0 t, E (t - s) (Φ s u)) :
    P.comp (Φ t) = Φ t := by
  ext u
  apply projected_volterra_solution_apply P E Φ ht u
  · intro τ hτ w
    exact congrArg (fun Q : X →L[ℂ] X => Q w) (hPE τ hτ)
  · exact hint u
  · exact hΦ u

end ArithCoh.Archimedean
