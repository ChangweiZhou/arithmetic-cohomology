module
public import RequestProject.Jorgenson.Degeneration.SpinRadialShiftedGaussian
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Global uniqueness by factorial iteration for the actual shifted free
Gaussian and the actual produced positive potential. -/
@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem radialShiftedVolterra_zero (ℓ k : ℝ) (hℓ : ℓ ≠ 0) {T : ℝ} (hT : 0 < T)
    (d : ℝ → RadialL2)
    (hbounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ T → ‖d t‖ ≤ C)
    (heq : ∀ t : ℝ, 0 < t → t ≤ T →
      d t = ∫ s in (0 : ℝ)..t,
        radialShiftedGaussianEvolution (radialPotentialBound ℓ k) (t - s)
          (radialPositiveWeightMultiplier ℓ k hℓ (d s))) :
    ∀ t : ℝ, 0 < t → t ≤ T → d t = 0 := by
  obtain ⟨C,hC,hbound⟩ := hbounded
  let B := radialPositiveWeightBound ℓ k
  have hB : 0 ≤ B := radialPositiveWeightBound_nonneg ℓ k
  have hM : 0 ≤ radialPotentialBound ℓ k := by dsimp [radialPotentialBound]; positivity
  have hind (n : ℕ) : ∀ t : ℝ, 0 < t → t ≤ T →
      ‖d t‖ ≤ C * (B * t) ^ n / n.factorial := by
    induction n with
    | zero => simpa using hbound
    | succ n hn =>
      intro t ht htT
      rw [heq t ht htT]
      have hi : IntervalIntegrable (fun s : ℝ => (B * C * B ^ n / n.factorial) * s ^ n) volume 0 t :=
        (continuous_const.mul (continuous_id.pow n)).intervalIntegrable 0 t
      calc
        _ ≤ ∫ s in (0 : ℝ)..t, (B * C * B ^ n / n.factorial) * s ^ n := by
          apply intervalIntegral.norm_integral_le_of_norm_le ht.le _ hi
          exact ae_of_all _ fun s hs => by
            calc
              _ ≤ ‖radialPositiveWeightMultiplier ℓ k hℓ (d s)‖ :=
                radialShiftedGaussianEvolution_contracts hM (sub_nonneg.mpr hs.2) _
              _ ≤ B * ‖d s‖ := radialPositiveWeightMultiplier_norm ℓ k hℓ _
              _ ≤ B * (C * (B * s) ^ n / n.factorial) :=
                mul_le_mul_of_nonneg_left (hn s hs.1 (hs.2.trans htT)) hB
              _ = _ := by rw [mul_pow]; ring
        _ = _ := by
          rw [intervalIntegral.integral_const_mul,integral_pow,Nat.factorial_succ]
          simp only [zero_pow (Nat.succ_ne_zero n),sub_zero,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
            mul_pow,pow_succ,div_eq_mul_inv,mul_inv_rev]
          ring
  intro t ht htT
  have hlim : Tendsto (fun n : ℕ => C * ((B * t) ^ n / n.factorial)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul (Real.summable_pow_div_factorial (B * t)).tendsto_atTop_zero)
  have hz : ‖d t‖ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Eventually.of_forall fun n => by simpa only [mul_div_assoc] using hind n t ht htT)
  exact norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))

end ArithCoh.Jorgenson.Degeneration.Spin
