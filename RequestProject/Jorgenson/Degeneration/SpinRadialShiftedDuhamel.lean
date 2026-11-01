module
public import RequestProject.Jorgenson.Degeneration.SpinRadialShiftedGaussian
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianJointAction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The SAME original spin heat evolution satisfies the positive shifted
variation-of-constants identity; no heat equation is supplied as an input. -/
@[expose] public noncomputable section
open MeasureTheory Filter Topology Set
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

theorem radialShiftedGaussianEvolution_apply_tendsto {ι : Type*} {l : Filter ι}
    (M : ℝ) (a : ι → ℝ) (v : ι → RadialL2) (t : ℝ) (u : RadialL2) (ht : 0 ≤ t)
    (ha : Tendsto a l (𝓝 t)) (hv : Tendsto v l (𝓝 u)) :
    Tendsto (fun i => radialShiftedGaussianEvolution M (a i) (v i)) l
      (𝓝 (radialShiftedGaussianEvolution M t u)) := by
  have hm : Tendsto (fun i => -M * a i) l (𝓝 (-M * t)) := tendsto_const_nhds.mul ha
  have he : Tendsto (fun i => Real.exp (-M * a i)) l (𝓝 (Real.exp (-M * t))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hm
  change Tendsto (fun i => Real.exp (-M * a i) • radialGaussianEvolution (a i) (v i)) l
    (𝓝 (Real.exp (-M * t) • radialGaussianEvolution t u))
  exact he.smul (radialGaussianEvolution_apply_tendsto a v t u ht ha hv)

theorem radialModeHeat_shifted_duhamel (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    radialModeHeat ℓ hℓ n t u =
      radialShiftedGaussianEvolution (radialPotentialBound ℓ (frequency n (1 / 2))) t u +
      ∫ s in (0 : ℝ)..t,
        radialShiftedGaussianEvolution (radialPotentialBound ℓ (frequency n (1 / 2))) (t - s)
          (radialPositiveWeightMultiplier ℓ (frequency n (1 / 2)) hℓ (radialModeHeat ℓ hℓ n s u)) := by
  let M := radialPotentialBound ℓ (frequency n (1 / 2))
  let W := radialPositiveWeightMultiplier ℓ (frequency n (1 / 2)) hℓ
  let B := radialPositiveWeightBound ℓ (frequency n (1 / 2))
  have hM : 0 ≤ M := by dsimp [M,radialPotentialBound]; positivity
  have hB : 0 ≤ B := radialPositiveWeightBound_nonneg ℓ _
  let v : ℝ → RadialL2 := fun s => radialModeHeat ℓ hℓ n s u
  let w : ℝ → RadialL2 := fun s => radialShiftedGaussianEvolution M (t - s) (v s)
  let g : ℝ → RadialL2 := fun s => radialShiftedGaussianEvolution M (t - s) (W (v s))
  have hgc : ContinuousOn g (Ioo 0 t) := by
    intro s hs
    have hG : ContinuousAt (fun r => radialGaussianEvolution (t - r)) s :=
      (radialGaussianEvolution_operator_hasDerivAt (sub_pos.mpr hs.2)).continuousAt.comp
        (continuous_const.sub continuous_id).continuousAt
    have hv : ContinuousAt (fun r => W (v r)) s :=
      W.continuous.continuousAt.comp (radialModeHeat_original_heatEquation ℓ hℓ n hs.1 u).continuousAt
    have he : Continuous (fun r : ℝ => Real.exp (-M * (t - r))) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
    exact (he.continuousAt.smul (hG.clm_apply hv)).continuousWithinAt
  have hbound (s : ℝ) (hs : s ∈ Ioo 0 t) : ‖g s‖ ≤ B * ‖u‖ := by
    calc
      _ ≤ ‖W (v s)‖ := radialShiftedGaussianEvolution_contracts hM (sub_nonneg.mpr hs.2.le) _
      _ ≤ B * ‖v s‖ := radialPositiveWeightMultiplier_norm ℓ _ hℓ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (radialModeHeat_contracts ℓ hℓ n hs.1 u) hB
  have hgi : IntegrableOn g (Ioo 0 t) :=
    (integrable_const (B * ‖u‖)).mono' (hgc.aestronglyMeasurable measurableSet_Ioo)
      (ae_restrict_of_forall_mem measurableSet_Ioo hbound)
  have h0 : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 (radialShiftedGaussianEvolution M t u)) := by
    have ha : Tendsto (fun s : ℝ => t - s) (𝓝[>] (0 : ℝ)) (𝓝 t) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub
        (tendsto_id'.mpr nhdsWithin_le_nhds : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0))
    exact radialShiftedGaussianEvolution_apply_tendsto M _ _ t u ht.le ha (radialModeHeat_initial ℓ hℓ n u)
  have hT : Tendsto w (𝓝[<] t) (𝓝 (v t)) := by
    have ha : Tendsto (fun s : ℝ => t - s) (𝓝[<] t) (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => t) (𝓝[<] t) (𝓝 t)).sub
        (tendsto_id'.mpr nhdsWithin_le_nhds : Tendsto (fun s : ℝ => s) (𝓝[<] t) (𝓝 t))
    have hv : Tendsto v (𝓝[<] t) (𝓝 (v t)) :=
      (radialModeHeat_original_heatEquation ℓ hℓ n ht u).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [radialShiftedGaussianEvolution_zero,ContinuousLinearMap.id_apply] using
      radialShiftedGaussianEvolution_apply_tendsto M _ _ 0 (v t) le_rfl ha hv
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht
    (fun s hs => radialModeHeat_shifted_duhamel_hasDerivAt ℓ hℓ n t s hs.1 hs.2 u)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mpr hgi) h0 hT
  change (∫ s in (0 : ℝ)..t, g s) = v t - radialShiftedGaussianEvolution M t u at hh
  change v t = radialShiftedGaussianEvolution M t u + ∫ s in (0 : ℝ)..t, g s
  exact (sub_eq_iff_eq_add.mp hh.symm).trans (by abel)

end ArithCoh.Jorgenson.Degeneration.Spin
