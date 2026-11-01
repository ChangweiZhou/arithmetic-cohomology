module
public import RequestProject.Jorgenson.Degeneration.SpinRadialAngularMass
public import RequestProject.Jorgenson.Degeneration.SpinRadialCutoffEnergy

/-! # Actual angular form coercivity and native spin cutoff localization -/
@[expose] public noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (ℓ k : ℝ) (hℓ : ℓ ≠ 0)

/-- Angular weighted mass is controlled already on the SAME complete factor
form domain; a localized vector need not be assumed in the Laplacian domain. -/
theorem radialAngularMass_le_factor_energy (u : (closedFactor ℓ k hℓ).domain) :
    (∫ r, radialAngularWeight ℓ k r * ‖(u : RadialL2) r‖ ^ 2) ≤
      ‖closedFactor ℓ k hℓ u‖ ^ 2 + (1 / 2 : ℝ) * ‖(u : RadialL2)‖ ^ 2 := by
  let uf : (closedFactor ℓ 0 hℓ).domain :=
    ⟨(u : RadialL2),(closedFactor_domain_iff_free ℓ k hℓ _).mp u.property⟩
  have hp := congrArg Complex.re (radialPotential_form_onDomain ℓ k hℓ uf uf)
  simp only [Complex.add_re] at hp
  have hb := radialAngularMass_le_potential ℓ k hℓ (u : RadialL2)
  have hn := sq_nonneg ‖closedFactor ℓ 0 hℓ uf‖
  change (⟪closedFactor ℓ k hℓ u,closedFactor ℓ k hℓ u⟫_ℂ).re =
    (⟪closedFactor ℓ 0 hℓ uf,closedFactor ℓ 0 hℓ uf⟫_ℂ).re +
      (⟪radialPotentialMultiplier ℓ k hℓ (u : RadialL2),(u : RadialL2)⟫_ℂ).re at hp
  have hs : (⟪closedFactor ℓ k hℓ u,closedFactor ℓ k hℓ u⟫_ℂ).re =
      ‖closedFactor ℓ k hℓ u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hf : (⟪closedFactor ℓ 0 hℓ uf,closedFactor ℓ 0 hℓ uf⟫_ℂ).re =
      ‖closedFactor ℓ 0 hℓ uf‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [hs,hf] at hp
  linarith

/-- Actual cutoff angular mass, bounded by the original Laplacian action and
the actual cutoff derivative error, with produced original form domain. -/
theorem closedRadialLaplacian_cutoff_angular_mass (φ : RadialTest)
    (hφ : star (radialTestBoundedContinuous φ) = radialTestBoundedContinuous φ)
    (u : (closedRadialLaplacian ℓ k hℓ).domain) :
    (∫ r, radialAngularWeight ℓ k r *
      ‖radialBoundedMultiplier (radialTestBoundedContinuous φ) (u : RadialL2) r‖ ^ 2) ≤
      (⟪closedRadialLaplacian ℓ k hℓ u,
        radialBoundedMultiplier (radialTestBoundedContinuous φ)
          (radialBoundedMultiplier (radialTestBoundedContinuous φ) (u : RadialL2))⟫_ℂ).re +
        ‖radialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ)) (u : RadialL2)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖radialBoundedMultiplier (radialTestBoundedContinuous φ) (u : RadialL2)‖ ^ 2 := by
  obtain ⟨hd,he⟩ := closedRadialLaplacian_cutoff_energy ℓ k hℓ φ hφ u
  have hh := radialAngularMass_le_factor_energy ℓ k hℓ
    ⟨radialBoundedMultiplier (radialTestBoundedContinuous φ) (u : RadialL2),hd⟩
  rw [he] at hh
  exact hh

theorem closedRadialLaplacian_cutoff_angular_mass_norm (φ : RadialTest)
    (hφ : star (radialTestBoundedContinuous φ) = radialTestBoundedContinuous φ)
    (hφ1 : ‖radialTestBoundedContinuous φ‖ ≤ 1)
    (u : (closedRadialLaplacian ℓ k hℓ).domain) :
    (∫ r, radialAngularWeight ℓ k r *
      ‖radialBoundedMultiplier (radialTestBoundedContinuous φ) (u : RadialL2) r‖ ^ 2) ≤
      ‖closedRadialLaplacian ℓ k hℓ u‖ *
        ‖radialBoundedMultiplier (radialTestBoundedContinuous φ) (u : RadialL2)‖ +
        ‖radialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ)) (u : RadialL2)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖radialBoundedMultiplier (radialTestBoundedContinuous φ) (u : RadialL2)‖ ^ 2 := by
  have hb := closedRadialLaplacian_cutoff_angular_mass ℓ k hℓ φ hφ u
  have hp := radialBoundedMultiplier_norm (radialTestBoundedContinuous φ)
    (radialBoundedMultiplier (radialTestBoundedContinuous φ) (u : RadialL2))
  have hi := (Complex.re_le_norm
    (inner ℂ (closedRadialLaplacian ℓ k hℓ u)
      (radialBoundedMultiplier (radialTestBoundedContinuous φ)
        (radialBoundedMultiplier (radialTestBoundedContinuous φ) (u : RadialL2))))).trans
    (norm_inner_le_norm _ _)
  have hc := mul_le_mul_of_nonneg_right hφ1
    (norm_nonneg (radialBoundedMultiplier (radialTestBoundedContinuous φ) (u : RadialL2)))
  have hh := mul_le_mul_of_nonneg_left (hp.trans (by simpa only [one_mul] using hc))
    (norm_nonneg (closedRadialLaplacian ℓ k hℓ u))
  linarith

end ArithCoh.Jorgenson.Degeneration.Spin
