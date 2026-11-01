module
public import RequestProject.Jorgenson.Degeneration.SpinRadialModeDuhamelDerivative
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianJointAction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Actual original spin heat satisfies the bounded-potential Duhamel formula -/
@[expose] public noncomputable section
open MeasureTheory Filter Topology Set
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

theorem radialModeHeat_duhamel (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    radialModeHeat ℓ hℓ n t u = radialGaussianEvolution t u -
      ∫ s in (0 : ℝ)..t, radialGaussianEvolution (t - s)
        (radialPotentialMultiplier ℓ (frequency n (1 / 2)) hℓ (radialModeHeat ℓ hℓ n s u)) := by
  let V := radialPotentialMultiplier ℓ (frequency n (1 / 2)) hℓ
  let M := radialPotentialBound ℓ (frequency n (1 / 2))
  have hM : 0 ≤ M := by dsimp [M, radialPotentialBound]; positivity
  let v : ℝ → RadialL2 := fun s => radialModeHeat ℓ hℓ n s u
  let w : ℝ → RadialL2 := fun s => radialGaussianEvolution (t - s) (v s)
  let g : ℝ → RadialL2 := fun s => -(radialGaussianEvolution (t - s) (V (v s)))
  have hgc : ContinuousOn g (Ioo 0 t) := by
    intro s hs
    have hG : ContinuousAt (fun r => radialGaussianEvolution (t - r)) s :=
      (radialGaussianEvolution_operator_hasDerivAt (sub_pos.mpr hs.2)).continuousAt.comp
        (continuous_const.sub continuous_id).continuousAt
    have hv : ContinuousAt (fun r => V (v r)) s :=
      V.continuous.continuousAt.comp (radialModeHeat_original_heatEquation ℓ hℓ n hs.1 u).continuousAt
    exact (hG.clm_apply hv).neg.continuousWithinAt
  have hbound (s : ℝ) (hs : s ∈ Ioo 0 t) : ‖g s‖ ≤ M * ‖u‖ := by
    change ‖-(radialGaussianEvolution (t - s) (V (v s)))‖ ≤ M * ‖u‖
    rw [norm_neg]
    calc
      _ ≤ ‖V (v s)‖ := radialGaussianEvolution_contracts _ _
      _ ≤ M * ‖v s‖ := (V.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (radialPotentialMultiplier_opNorm_le ℓ (frequency n (1 / 2)) hℓ) (norm_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_left (radialModeHeat_contracts ℓ hℓ n hs.1 u)
        hM
  have hgi : IntegrableOn g (Ioo 0 t) :=
    (integrable_const (M * ‖u‖)).mono' (hgc.aestronglyMeasurable measurableSet_Ioo)
      (ae_restrict_of_forall_mem measurableSet_Ioo hbound)
  have h0 : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 (radialGaussianEvolution t u)) := by
    have ha : Tendsto (fun s : ℝ => t - s) (𝓝[>] (0 : ℝ)) (𝓝 t) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub
        (tendsto_id'.mpr nhdsWithin_le_nhds : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0))
    exact radialGaussianEvolution_apply_tendsto _ _ t u ht.le ha (radialModeHeat_initial ℓ hℓ n u)
  have hT : Tendsto w (𝓝[<] t) (𝓝 (v t)) := by
    have ha : Tendsto (fun s : ℝ => t - s) (𝓝[<] t) (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => t) (𝓝[<] t) (𝓝 t)).sub
        (tendsto_id'.mpr nhdsWithin_le_nhds : Tendsto (fun s : ℝ => s) (𝓝[<] t) (𝓝 t))
    have hv : Tendsto v (𝓝[<] t) (𝓝 (v t)) :=
      (radialModeHeat_original_heatEquation ℓ hℓ n ht u).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [radialGaussianEvolution_zero] using
      radialGaussianEvolution_apply_tendsto _ _ 0 (v t) le_rfl ha hv
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht
    (fun s hs => radialModeHeat_duhamel_hasDerivAt ℓ hℓ n t s hs.1 hs.2 u)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mpr hgi) h0 hT
  change (∫ s in (0 : ℝ)..t, -(radialGaussianEvolution (t - s) (V (v s)))) =
    v t - radialGaussianEvolution t u at hh
  rw [intervalIntegral.integral_neg] at hh
  change v t = radialGaussianEvolution t u - ∫ s in (0 : ℝ)..t, radialGaussianEvolution (t - s) (V (v s))
  exact (sub_eq_iff_eq_add.mp hh.symm).trans (by abel)

end ArithCoh.Jorgenson.Degeneration.Spin
