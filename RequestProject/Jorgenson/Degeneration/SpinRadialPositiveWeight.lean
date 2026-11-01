module
public import RequestProject.Jorgenson.Degeneration.SpinRadialLaplacianPerturbation

/-! # Produced positive shifted spin potential for Gaussian domination

Shift by the actual fixed-mode upper bound M. The positive weight M−V lies
between 0 and M+1/2; its later exp(Mt) shift cancels to a uniform exp(t/2).
The Gaussian domination itself is not asserted in this producer.
-/
@[expose] public noncomputable section
open MeasureTheory Filter
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Spin

def radialPositiveWeight (ℓ k r : ℝ) : ℝ := radialPotentialBound ℓ k - radialPotential ℓ k r

def radialPositiveWeightBound (ℓ k : ℝ) : ℝ := radialPotentialBound ℓ k + 1 / 2

theorem radialPositiveWeightBound_nonneg (ℓ k : ℝ) : 0 ≤ radialPositiveWeightBound ℓ k := by
  dsimp [radialPositiveWeightBound,radialPotentialBound]
  positivity

theorem radialPositiveWeight_nonneg (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (r : ℝ) :
    0 ≤ radialPositiveWeight ℓ k r := by
  have hh := (le_abs_self (radialPotential ℓ k r)).trans (radialPotential_abs_bound hℓ k r)
  exact sub_nonneg.mpr hh

theorem radialPositiveWeight_le (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (r : ℝ) :
    radialPositiveWeight ℓ k r ≤ radialPositiveWeightBound ℓ k := by
  have hh := radialPotential_uniform_lower hℓ k r
  dsimp only [radialPositiveWeight,radialPositiveWeightBound]
  linarith

theorem radialPositiveWeight_contDiff (ℓ k : ℝ) (hℓ : ℓ ≠ 0) :
    ContDiff ℝ ∞ (radialPositiveWeight ℓ k) :=
  contDiff_const.sub (radialPotential_contDiff hℓ k)

def radialPositiveWeightMultiplier (ℓ k : ℝ) (hℓ : ℓ ≠ 0) : RadialL2 →L[ℂ] RadialL2 :=
  (radialPotentialBound ℓ k : ℂ) • ContinuousLinearMap.id ℂ RadialL2 - radialPotentialMultiplier ℓ k hℓ

theorem radialPositiveWeightMultiplier_ae (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (u : RadialL2) :
    (radialPositiveWeightMultiplier ℓ k hℓ u : ℝ → ℂ) =ᵐ[volume]
      fun r => (radialPositiveWeight ℓ k r : ℂ) * u r := by
  have he : radialPositiveWeightMultiplier ℓ k hℓ u =
      (radialPotentialBound ℓ k : ℂ) • u - radialPotentialMultiplier ℓ k hℓ u := rfl
  rw [he]
  filter_upwards [Lp.coeFn_sub ((radialPotentialBound ℓ k : ℂ) • u) (radialPotentialMultiplier ℓ k hℓ u),
    Lp.coeFn_smul (radialPotentialBound ℓ k : ℂ) u,radialPotentialMultiplier_ae ℓ k hℓ u]
    with r h1 h2 h3
  rw [h1,Pi.sub_apply,h2,Pi.smul_apply,h3]
  change (radialPotentialBound ℓ k : ℂ) * u r - (radialPotential ℓ k r : ℂ) * u r =
    ((radialPotentialBound ℓ k - radialPotential ℓ k r : ℝ) : ℂ) * u r
  push_cast
  ring

theorem radialPositiveWeightMultiplier_norm (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (u : RadialL2) :
    ‖radialPositiveWeightMultiplier ℓ k hℓ u‖ ≤ radialPositiveWeightBound ℓ k * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [radialPositiveWeightMultiplier_ae ℓ k hℓ u] with r hr
  rw [hr,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (radialPositiveWeight_nonneg ℓ k hℓ r)]
  exact mul_le_mul_of_nonneg_right (radialPositiveWeight_le ℓ k hℓ r) (norm_nonneg _)

theorem radialPositiveWeightMultiplier_opNorm (ℓ k : ℝ) (hℓ : ℓ ≠ 0) :
    ‖radialPositiveWeightMultiplier ℓ k hℓ‖ ≤ radialPositiveWeightBound ℓ k :=
  (radialPositiveWeightMultiplier ℓ k hℓ).opNorm_le_bound
    (radialPositiveWeightBound_nonneg ℓ k) (radialPositiveWeightMultiplier_norm ℓ k hℓ)

theorem radialPositiveWeight_exp_cancellation (ℓ k t : ℝ) :
    Real.exp (-(radialPotentialBound ℓ k) * t) *
      Real.exp (radialPositiveWeightBound ℓ k * t) = Real.exp (t / 2) := by
  rw [← Real.exp_add]
  congr 1
  unfold radialPositiveWeightBound
  ring

end ArithCoh.Jorgenson.Degeneration.Spin
