module
public import RequestProject.Jorgenson.Degeneration.SpinRadialUniformHeatEnergy

/-! # Actual angular weighted mass controlled by the original spin energy

The growing mode barrier is integrated on the SAME actual L2 heat output.
It is not replaced by a Dirichlet problem on a different radial domain.
-/
@[expose] public noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

def radialAngularWeight (ℓ k r : ℝ) : ℝ := k ^ 2 / (2 * warp ℓ r ^ 2)

theorem radialAngularWeight_nonneg (ℓ k r : ℝ) : 0 ≤ radialAngularWeight ℓ k r :=
  div_nonneg (sq_nonneg _) (by positivity)

theorem radialAngularWeight_le_potential (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (r : ℝ) :
    radialAngularWeight ℓ k r ≤ radialPotential ℓ k r + 1 / 2 := by
  have hh := radialPotential_lower hℓ k r
  change k ^ 2 / (2 * warp ℓ r ^ 2) ≤ _
  linarith

theorem radialAngularWeight_bound (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (r : ℝ) :
    radialAngularWeight ℓ k r ≤ radialPotentialBound ℓ k + 1 / 2 := by
  have hh := radialAngularWeight_le_potential ℓ k hℓ r
  have hb := radialPotential_abs_bound hℓ k r
  have hc := le_abs_self (radialPotential ℓ k r)
  dsimp only [radialPotentialBound]
  linarith

theorem radialAngularWeight_continuous (ℓ k : ℝ) (hℓ : ℓ ≠ 0) :
    Continuous (radialAngularWeight ℓ k) := by
  unfold radialAngularWeight warp
  fun_prop (disch := intro r; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero hℓ (Real.cosh_pos r).ne')))

variable (ℓ k : ℝ) (hℓ : ℓ ≠ 0)

private theorem potential_inner_integrand (u : RadialL2) :
    (fun r => (⟪radialPotentialMultiplier ℓ k hℓ u r,u r⟫_ℂ).re) =ᵐ[volume]
      fun r => radialPotential ℓ k r * ‖u r‖ ^ 2 := by
  filter_upwards [radialPotentialMultiplier_ae ℓ k hℓ u] with r hr
  rw [hr]
  change (⟪(radialPotential ℓ k r : ℂ) • u r,u r⟫_ℂ).re = _
  simp [RCLike.inner_apply,Complex.sq_norm,Complex.normSq_apply]
  ring

include hℓ in
theorem radialPotential_integrand_integrable (u : RadialL2) :
    Integrable (fun r => radialPotential ℓ k r * ‖u r‖ ^ 2) :=
  ((L2.integrable_inner (𝕜 := ℂ) (radialPotentialMultiplier ℓ k hℓ u) u).re).congr
    (potential_inner_integrand ℓ k hℓ u)

theorem radialPotentialMultiplier_inner_integral (u : RadialL2) :
    (⟪radialPotentialMultiplier ℓ k hℓ u,u⟫_ℂ).re =
      ∫ r, radialPotential ℓ k r * ‖u r‖ ^ 2 := by
  rw [L2.inner_def,← RCLike.re_eq_complex_re,← integral_re
    (L2.integrable_inner (𝕜 := ℂ) (radialPotentialMultiplier ℓ k hℓ u) u)]
  exact integral_congr_ae (potential_inner_integrand ℓ k hℓ u)

include hℓ in
theorem radialAngularMass_integrable (u : RadialL2) :
    Integrable (fun r => radialAngularWeight ℓ k r * ‖u r‖ ^ 2) := by
  have hs : Integrable (fun r => ‖u r‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  apply (hs.const_mul (radialPotentialBound ℓ k + 1 / 2)).mono'
    ((radialAngularWeight_continuous ℓ k hℓ).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable u).norm.pow 2))
  exact Eventually.of_forall fun r => by
    change ‖radialAngularWeight ℓ k r * ‖u r‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (radialAngularWeight_nonneg ℓ k r) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (radialAngularWeight_bound ℓ k hℓ r) (sq_nonneg _)

theorem radialAngularMass_le_potential (u : RadialL2) :
    (∫ r, radialAngularWeight ℓ k r * ‖u r‖ ^ 2) ≤
      (⟪radialPotentialMultiplier ℓ k hℓ u,u⟫_ℂ).re + (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
  have hs : Integrable (fun r => ‖u r‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  rw [radialPotentialMultiplier_inner_integral,ArithCoh.Archimedean.complexL2_norm_sq_integral,
    ← integral_const_mul,← integral_add (radialPotential_integrand_integrable ℓ k hℓ u)
      (hs.const_mul (1 / 2 : ℝ))]
  apply integral_mono (radialAngularMass_integrable ℓ k hℓ u)
    ((radialPotential_integrand_integrable ℓ k hℓ u).add (hs.const_mul (1 / 2 : ℝ)))
  intro r
  change radialAngularWeight ℓ k r * ‖u r‖ ^ 2 ≤
    radialPotential ℓ k r * ‖u r‖ ^ 2 + (1 / 2 : ℝ) * ‖u r‖ ^ 2
  have hh := mul_le_mul_of_nonneg_right (radialAngularWeight_le_potential ℓ k hℓ r) (sq_nonneg ‖u r‖)
  nlinarith

theorem radialAngularMass_le_spin_energy (u : (closedRadialLaplacian ℓ k hℓ).domain) :
    (∫ r, radialAngularWeight ℓ k r * ‖(u : RadialL2) r‖ ^ 2) ≤
      (⟪closedRadialLaplacian ℓ k hℓ u,(u : RadialL2)⟫_ℂ).re +
        (1 / 2 : ℝ) * ‖(u : RadialL2)‖ ^ 2 := by
  have hh := congrArg (fun v : RadialL2 => (⟪v,(u : RadialL2)⟫_ℂ).re)
    (spinLaplacian_action_free ℓ k hℓ u)
  simp only [inner_add_left,Complex.add_re] at hh
  have hf := closedRadialLaplacian_nonnegative ℓ 0 hℓ
    ⟨(u : RadialL2),(spinLaplacian_domain_iff_free ℓ k hℓ _).mp u.property⟩
  have hb := radialAngularMass_le_potential ℓ k hℓ (u : RadialL2)
  linarith

end ArithCoh.Jorgenson.Degeneration.Spin
