module
public import RequestProject.Jorgenson.Degeneration.SpinRadialModeDuhamelDerivative
public import RequestProject.Jorgenson.Degeneration.SpinRadialPositiveWeight

/-! Shifted free Gaussian on the same original radial Hilbert space. -/
@[expose] public noncomputable section
open MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

def radialShiftedGaussianEvolution (M t : ℝ) : RadialL2 →L[ℂ] RadialL2 :=
  Real.exp (-M * t) • radialGaussianEvolution t

theorem radialShiftedGaussianEvolution_zero (M : ℝ) :
    radialShiftedGaussianEvolution M 0 = ContinuousLinearMap.id ℂ RadialL2 := by
  ext u
  simp [radialShiftedGaussianEvolution,radialGaussianEvolution_zero]

theorem radialShiftedGaussianEvolution_contracts {M t : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t) (u : RadialL2) :
    ‖radialShiftedGaussianEvolution M t u‖ ≤ ‖u‖ := by
  change ‖Real.exp (-M * t) • radialGaussianEvolution t u‖ ≤ ‖u‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have hh : Real.exp (-M * t) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hM) ht)
  exact (mul_le_mul_of_nonneg_left (radialGaussianEvolution_contracts t u) (Real.exp_pos _).le).trans
    (mul_le_of_le_one_left (norm_nonneg _) hh)

theorem radialModeHeat_shifted_duhamel_hasDerivAt (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    (t s : ℝ) (hs : 0 < s) (hst : s < t) (u : RadialL2) :
    HasDerivAt (fun r => radialShiftedGaussianEvolution (radialPotentialBound ℓ (frequency n (1 / 2))) (t - r)
      (radialModeHeat ℓ hℓ n r u))
      (radialShiftedGaussianEvolution (radialPotentialBound ℓ (frequency n (1 / 2))) (t - s)
        (radialPositiveWeightMultiplier ℓ (frequency n (1 / 2)) hℓ (radialModeHeat ℓ hℓ n s u))) s := by
  let M := radialPotentialBound ℓ (frequency n (1 / 2))
  have he : HasDerivAt (fun r : ℝ => Real.exp (-M * (t - r)))
      (Real.exp (-M * (t - s)) * M) s := by
    convert (((hasDerivAt_const s (-M)).mul ((hasDerivAt_const s t).sub (hasDerivAt_id s))).exp) using 1 <;> dsimp only [Pi.mul_apply,Pi.sub_apply,id_eq] <;> ring
  have hh := he.smul (radialModeHeat_duhamel_hasDerivAt ℓ hℓ n t s hs hst u)
  convert hh using 1
  conv_rhs => rw [add_comm]
  change Real.exp (-M * (t - s)) •
      (radialGaussianEvolution (t - s)
        ((M : ℂ) • radialModeHeat ℓ hℓ n s u -
          radialPotentialMultiplier ℓ (frequency n (1 / 2)) hℓ (radialModeHeat ℓ hℓ n s u))) =
    (Real.exp (-M * (t - s)) * M) •
      radialGaussianEvolution (t - s) (radialModeHeat ℓ hℓ n s u) +
      Real.exp (-M * (t - s)) •
        (-(radialGaussianEvolution (t - s)
          (radialPotentialMultiplier ℓ (frequency n (1 / 2)) hℓ (radialModeHeat ℓ hℓ n s u))))
  have hreal (v : RadialL2) : (M : ℂ) • v = M • v :=
    (RCLike.real_smul_eq_coe_smul (K := ℂ) M v).symm
  rw [map_sub,map_smul,hreal,smul_sub,← mul_smul,sub_eq_add_neg,smul_neg]

end ArithCoh.Jorgenson.Degeneration.Spin
