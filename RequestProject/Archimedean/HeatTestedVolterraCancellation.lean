module

public import RequestProject.Archimedean.HeatTestedDuhamel

/-!
# Cancellation of the tested residual in the corrected heat family

The Duhamel identity is supplied by `heatTestedDuhamel`. The positive
resolvent convention is Φ + E * Φ = E, so the corrected family is Q - Q * Φ.
All time integrals below are genuine Bochner integrals of integrable vectors.
-/

@[expose] public noncomputable section

open Set MeasureTheory

namespace ArithCoh.Archimedean

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

theorem heatTestedVolterraCancellation
    (ℓ : X →L[ℂ] ℂ) (m : Y →L[ℂ] ℂ) (t : ℝ) (f q w : X)
    (dq dw : ℝ → Y) (e φ eφ : ℝ → X)
    (hdq : Integrable dq (volume.restrict (Ioo 0 t)))
    (hdw : Integrable dw (volume.restrict (Ioo 0 t)))
    (hφ : Integrable φ (volume.restrict (Ioo 0 t)))
    (heφ : Integrable eφ (volume.restrict (Ioo 0 t)))
    (hInitial : ℓ q = ℓ f + ∫ r in Ioo 0 t, -m (dq r) + ℓ (e r))
    (hDuhamel : ℓ w = (∫ r in Ioo 0 t, ℓ (φ r)) +
      ∫ r in Ioo 0 t, -m (dw r) + ℓ (eφ r))
    (hResolvent : ∀ r ∈ Ioo 0 t, e r = φ r + eφ r) :
    ℓ (q - w) = ℓ f - ∫ r in Ioo 0 t, m (dq r - dw r) := by
  have he : Integrable e (volume.restrict (Ioo 0 t)) := by
    apply (hφ.add heφ).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact (hResolvent r hr).symm
  have hnegdq : Integrable (fun r => -m (dq r)) (volume.restrict (Ioo 0 t)) :=
    (m.integrable_comp hdq).neg
  have hnegdw : Integrable (fun r => -m (dw r)) (volume.restrict (Ioo 0 t)) :=
    (m.integrable_comp hdw).neg
  have hres : (∫ r in Ioo 0 t, ℓ (e r)) =
      (∫ r in Ioo 0 t, ℓ (φ r)) + ∫ r in Ioo 0 t, ℓ (eφ r) := by
    calc
      _ = ∫ r in Ioo 0 t, ℓ (φ r) + ℓ (eφ r) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro r hr
        change ℓ (e r) = ℓ (φ r) + ℓ (eφ r)
        rw [hResolvent r hr, map_add]
      _ = _ := integral_add (ℓ.integrable_comp hφ) (ℓ.integrable_comp heφ)
  have hdiff : (∫ r in Ioo 0 t, m (dq r - dw r)) =
      (∫ r in Ioo 0 t, m (dq r)) - ∫ r in Ioo 0 t, m (dw r) := by
    simp_rw [map_sub]
    exact integral_sub (m.integrable_comp hdq) (m.integrable_comp hdw)
  rw [integral_add hnegdq (ℓ.integrable_comp he), integral_neg] at hInitial
  rw [integral_add hnegdw (ℓ.integrable_comp heφ), integral_neg] at hDuhamel
  rw [map_sub, hInitial, hDuhamel, hdiff, hres]
  ring

end ArithCoh.Archimedean
