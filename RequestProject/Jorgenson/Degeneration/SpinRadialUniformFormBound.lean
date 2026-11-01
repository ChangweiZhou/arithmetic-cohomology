module
public import RequestProject.Jorgenson.Degeneration.SpinRadialLaplacianPerturbation
public import RequestProject.Archimedean.HeatKernelSchurBasisSquareSum

/-! # Original free radial energy bounded uniformly by spin energy

The pointwise potential lower bound -1/2 is transferred to the SAME actual
L2 multiplication operator and full original unbounded Laplacian domains.
-/
@[expose] public noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (ℓ k : ℝ) (hℓ : ℓ ≠ 0)

theorem radialPotentialMultiplier_uniform_lower (u : RadialL2) :
    -(1 / 2 : ℝ) * ‖u‖ ^ 2 ≤
      (⟪radialPotentialMultiplier ℓ k hℓ u, u⟫_ℂ).re := by
  let V := radialPotentialMultiplier ℓ k hℓ
  have hp : (fun r => (⟪V u r,u r⟫_ℂ).re) =ᵐ[volume]
      fun r => radialPotential ℓ k r * ‖u r‖ ^ 2 := by
    filter_upwards [radialPotentialMultiplier_ae ℓ k hℓ u] with r hr
    rw [hr]
    change (⟪(radialPotential ℓ k r : ℂ) • u r,u r⟫_ℂ).re = _
    simp [RCLike.inner_apply,Complex.sq_norm,Complex.normSq_apply]
    ring
  have hi := (L2.integrable_inner (𝕜 := ℂ) (V u) u).re
  have hs : Integrable (fun r => ‖u r‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hb := integral_mono_ae (hs.const_mul (-(1 / 2 : ℝ))) (hi.congr hp)
    (Eventually.of_forall fun r =>
      mul_le_mul_of_nonneg_right (radialPotential_uniform_lower hℓ k r) (sq_nonneg ‖u r‖))
  rw [integral_const_mul, ← ArithCoh.Archimedean.complexL2_norm_sq_integral] at hb
  have he : (∫ r, radialPotential ℓ k r * ‖u r‖ ^ 2) = (⟪V u,u⟫_ℂ).re := by
    rw [L2.inner_def, ← RCLike.re_eq_complex_re, ← integral_re (L2.integrable_inner (𝕜 := ℂ) (V u) u)]
    exact integral_congr_ae hp.symm
  exact hb.trans_eq he

/-- The constant is independent of BOTH pinching length and angular mode. -/
theorem spinLaplacian_free_energy_le
    (u : (closedRadialLaplacian ℓ k hℓ).domain) :
    (⟪closedRadialLaplacian ℓ 0 hℓ
      ⟨(u : RadialL2),(spinLaplacian_domain_iff_free ℓ k hℓ _).mp u.property⟩,
      (u : RadialL2)⟫_ℂ).re ≤
    (⟪closedRadialLaplacian ℓ k hℓ u,(u : RadialL2)⟫_ℂ).re + (1 / 2 : ℝ) * ‖(u : RadialL2)‖ ^ 2 := by
  have hh := congrArg (fun v : RadialL2 => (⟪v,(u : RadialL2)⟫_ℂ).re)
    (spinLaplacian_action_free ℓ k hℓ u)
  simp only [inner_add_left,Complex.add_re] at hh
  have hb := radialPotentialMultiplier_uniform_lower ℓ k hℓ (u : RadialL2)
  linarith

end ArithCoh.Jorgenson.Degeneration.Spin
