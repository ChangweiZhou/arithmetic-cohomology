module
public import RequestProject.Jorgenson.Degeneration.SpinRadialResidualAction
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianTimeContinuity

/-! # The actual residual-sum forcing is genuinely Bochner integrable -/
@[expose] public noncomputable section
open MeasureTheory Set
namespace ArithCoh.Jorgenson.Degeneration.Spin
open ArithCoh.Archimedean

theorem spinRadialResolvent_heat_integrable (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    IntegrableOn (fun s => radialGaussianEvolution (t - s)
      (spinRadialResolventAction ℓ k hℓ s u)) (Ioo 0 t) := by
  have hm := positiveStrongAction_shift_aestronglyMeasurable
    radialGaussianEvolution (fun v s hs => radialGaussianEvolution_continuousAt hs v)
    (fun s => spinRadialResolventAction ℓ k hℓ s u) t
    (spinRadialResolventAction_stronglyMeasurable ℓ k hℓ u).aestronglyMeasurable
  apply ((integrableOn_chartHeatTime_inv_sqrt ht).const_mul
    (2 * spinRadialResidualConstant ℓ k * ‖u‖)).mono' hm
  apply ae_restrict_of_forall_mem measurableSet_Ioo
  intro s hs
  calc
    _ ≤ ‖spinRadialResolventAction ℓ k hℓ s u‖ := radialGaussianEvolution_contracts _ _
    _ ≤ (2 * spinRadialResidualConstant ℓ k / Real.sqrt s) * ‖u‖ :=
      spinRadialResolventAction_norm ℓ k hℓ hs.1 u
    _ = _ := by ring

theorem spinRadialResolvent_potential_heat_integrable (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    IntegrableOn (fun s => radialPotentialMultiplier ℓ k hℓ
      (radialGaussianEvolution (t - s) (spinRadialResolventAction ℓ k hℓ s u))) (Ioo 0 t) :=
  (radialPotentialMultiplier ℓ k hℓ).integrable_comp (spinRadialResolvent_heat_integrable ℓ k hℓ ht u)

end ArithCoh.Jorgenson.Degeneration.Spin
