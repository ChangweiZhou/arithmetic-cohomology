module
public import RequestProject.Jorgenson.Degeneration.SpinRadialResidualEnvelope
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianEvolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Local uniqueness for the actual bounded-potential mild equation -/
@[expose] public noncomputable section
open MeasureTheory Set
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem spinRadialResidualTime_contracts (ℓ k : ℝ) :
    radialPotentialBound ℓ k * spinRadialResidualTime ℓ k < 1 := by
  let T := spinRadialResidualTime ℓ k
  let C := spinRadialResidualConstant ℓ k
  let M := radialPotentialBound ℓ k
  have hT : 0 < T := spinRadialResidualTime_pos ℓ k
  have hT1 : T ≤ 1 := min_le_left _ _
  have hC : 0 ≤ C := (spinRadialResidualConstant_pos ℓ k).le
  have hs1 : Real.sqrt T ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hT1
  have hTs : T ≤ Real.sqrt T := by nlinarith [Real.sq_sqrt hT.le, Real.sqrt_nonneg T]
  have hMC : M ≤ C := by dsimp [M, C, spinRadialResidualConstant]; linarith
  have hbound : M * T ≤ C * Real.sqrt T :=
    (mul_le_mul_of_nonneg_right hMC hT.le).trans (mul_le_mul_of_nonneg_left hTs hC)
  have hh := spinRadialResidual_half ℓ k (t := T) le_rfl
  have hf : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hm := mul_le_mul_of_nonneg_right hf (mul_nonneg hC (Real.sqrt_nonneg T))
  change 2 * Real.pi * C * Real.sqrt T ≤ 1 / 2 at hh
  nlinarith

/-- A bounded zero-initial mild difference on the produced interval vanishes.
No regularity, PDE or uniqueness endpoint is inserted into the hypothesis:
the only equation is the literal Gaussian/potential Bochner integral. -/
theorem spinRadialVolterra_zero (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (d : ℝ → RadialL2)
    (hbounded : ∃ B : ℝ, ∀ s : ℝ, 0 < s → s ≤ spinRadialResidualTime ℓ k → ‖d s‖ ≤ B)
    (heq : ∀ t : ℝ, 0 < t → t ≤ spinRadialResidualTime ℓ k →
      d t = -(∫ s in (0 : ℝ)..t, radialGaussianEvolution (t - s)
        (radialPotentialMultiplier ℓ k hℓ (d s)))) :
    ∀ t : ℝ, 0 < t → t ≤ spinRadialResidualTime ℓ k → d t = 0 := by
  let T := spinRadialResidualTime ℓ k
  let M := radialPotentialBound ℓ k
  let A : Set ℝ := {r | ∃ s : ℝ, 0 < s ∧ s ≤ T ∧ r = ‖d s‖}
  have hT : 0 < T := spinRadialResidualTime_pos ℓ k
  have hA : A.Nonempty := ⟨‖d T‖, T, hT, le_rfl, rfl⟩
  obtain ⟨B, hB⟩ := hbounded
  have hAb : BddAbove A := ⟨B, by
    rintro r ⟨s, hs, hsT, rfl⟩
    exact hB s hs hsT⟩
  let S := sSup A
  have hd (s : ℝ) (hs : 0 < s) (hsT : s ≤ T) : ‖d s‖ ≤ S :=
    le_csSup hAb ⟨s, hs, hsT, rfl⟩
  have hS : 0 ≤ S := (norm_nonneg (d T)).trans (hd T hT le_rfl)
  have hM : 0 ≤ M := radialPotentialBound_nonneg ℓ k
  have hnorm (t : ℝ) (ht : 0 < t) (htT : t ≤ T) : ‖d t‖ ≤ M * S * T := by
    rw [heq t ht htT, norm_neg]
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := t) (C := M * S) (fun s hs => by
        rw [uIoc_of_le ht.le] at hs
        calc
          ‖radialGaussianEvolution (t - s) (radialPotentialMultiplier ℓ k hℓ (d s))‖ ≤
              ‖radialPotentialMultiplier ℓ k hℓ (d s)‖ := radialGaussianEvolution_contracts _ _
          _ ≤ M * ‖d s‖ := ((radialPotentialMultiplier ℓ k hℓ).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (radialPotentialMultiplier_opNorm_le ℓ k hℓ) (norm_nonneg _))
          _ ≤ M * S := mul_le_mul_of_nonneg_left (hd s hs.1 (hs.2.trans htT)) hM)
    calc
      _ ≤ M * S * t := by simpa only [sub_zero, abs_of_pos ht] using hh
      _ ≤ _ := mul_le_mul_of_nonneg_left htT (mul_nonneg hM hS)
  have hsup : S ≤ M * S * T := csSup_le hA (by
    rintro r ⟨s, hs, hsT, rfl⟩
    exact hnorm s hs hsT)
  have hzero : S = 0 := by
    by_contra he
    have hpos : 0 < S := lt_of_le_of_ne hS (Ne.symm he)
    have hh := mul_lt_mul_of_pos_right (spinRadialResidualTime_contracts ℓ k) hpos
    change M * T * S < 1 * S at hh
    nlinarith
  intro t ht htT
  have hh := hd t ht htT
  rw [hzero] at hh
  exact norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))

end ArithCoh.Jorgenson.Degeneration.Spin
