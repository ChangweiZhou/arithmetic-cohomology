module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderCutoffDuhamelDerivative
public import RequestProject.Jorgenson.Degeneration.SpinCylinderCutoffDuhamelIntegrability
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatJointInitial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The actual original cylinder heat cutoff Duhamel identity including both endpoints. -/
@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem cylinderHeat_cutoff_duhamel (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 < t)
    (φ : RadialTest)
    (hφ : star (radialTestBoundedContinuous φ) = radialTestBoundedContinuous φ)
    (u : CylinderL2) :
    cylinderRadialBoundedMultiplier (radialTestBoundedContinuous φ) (cylinderHeatPositiveTime ℓ hℓ t u) -
      cylinderHeatPositiveTime ℓ hℓ t (cylinderRadialBoundedMultiplier (radialTestBoundedContinuous φ) u) =
      ∫ s in (0 : ℝ)..t, cylinderHeatPositiveTime ℓ hℓ (t - s)
        (cylinderHeatCutoffErrorReal ℓ hℓ φ s u) := by
  let M := cylinderRadialBoundedMultiplier (radialTestBoundedContinuous φ)
  let v := fun s => M (cylinderHeatPositiveTime ℓ hℓ s u)
  let F := fun s => cylinderHeatPositiveTime ℓ hℓ (t - s) (v s)
  let g := fun s => cylinderHeatPositiveTime ℓ hℓ (t - s) (cylinderHeatCutoffErrorReal ℓ hℓ φ s u)
  have h0 : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (cylinderHeatPositiveTime ℓ hℓ t (M u))) := by
    have ha : Tendsto (fun s : ℝ => t - s) (𝓝[>] (0 : ℝ)) (𝓝 t) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub
        (tendsto_id'.mpr nhdsWithin_le_nhds : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0))
    have hv := M.continuous.tendsto u |>.comp (cylinderHeat_tendsto_initial ℓ hℓ u)
    have hH := (cylinderHeatPositiveTime_continuousAt ℓ hℓ ht).tendsto.comp ha
    have hev : Continuous (fun p : (CylinderL2 →L[ℂ] CylinderL2) × CylinderL2 => p.1 p.2) :=
      isBoundedBilinearMap_apply.continuous
    exact (hev.tendsto (cylinderHeatPositiveTime ℓ hℓ t,M u)).comp (hH.prodMk_nhds hv)
  have hT : Tendsto F (𝓝[<] t) (𝓝 (v t)) := by
    have ha : Tendsto (fun s : ℝ => t - s) (𝓝[<] t) (𝓝 (0 : ℝ)) := by
      simpa only [sub_self] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => t) (𝓝[<] t) (𝓝 t)).sub
        (tendsto_id'.mpr nhdsWithin_le_nhds : Tendsto (fun s : ℝ => s) (𝓝[<] t) (𝓝 t))
    have hap : Tendsto (fun s : ℝ => t - s) (𝓝[<] t) (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨ha,by
        filter_upwards [eventually_mem_nhdsWithin] with s hs
        change 0 < t - s
        exact sub_pos.mpr (show s < t from hs)⟩
    have hv : Tendsto v (𝓝[<] t) (𝓝 (v t)) :=
      (M.continuous.continuousAt.comp (cylinderHeatPositiveTime_apply_hasDerivAt ℓ hℓ ht u).continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds
    exact cylinderHeat_apply_initial_tendsto ℓ hℓ (fun s => t - s) v (v t) hap hv
  have hi := cylinderHeat_cutoff_forcing_integrable ℓ hℓ ht φ u
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht
    (fun s hs => by
      simpa only [F,v,M,g,cylinderHeatCutoffErrorReal_positive ℓ hℓ φ hs.1] using
        cylinderHeat_cutoff_duhamel_hasDerivAt ℓ hℓ t s hs.1 hs.2 φ hφ u)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mpr hi) h0 hT
  exact hh.symm

end ArithCoh.Jorgenson.Degeneration.Spin
