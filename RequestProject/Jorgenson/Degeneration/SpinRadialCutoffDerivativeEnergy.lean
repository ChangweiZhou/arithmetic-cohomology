module
public import RequestProject.Jorgenson.Degeneration.SpinRadialCutoffPointEnergy
public import RequestProject.Jorgenson.Degeneration.SpinRadialCutoffEnergy

/-! Localized native radial derivative energy with constants independent of spin
mode and cylinder length, derived from the actual closed-factor cutoff energy. -/
@[expose] public noncomputable section
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem closedSpinLaplacian_cutoff_derivative_energy (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    (φ : RadialTest)
    (hφ : star (radialTestBoundedContinuous φ) = radialTestBoundedContinuous φ)
    (u : (closedRadialLaplacian ℓ k hℓ).domain) :
    ∃ hu : (u : RadialL2) ∈ (closedFactor ℓ 0 hℓ).domain,
      ‖radialBoundedMultiplier (radialTestBoundedContinuous φ)
        (closedFactor ℓ 0 hℓ ⟨(u : RadialL2),hu⟩)‖ ^ 2 ≤
      2 * ‖closedRadialLaplacian ℓ k hℓ u‖ *
        ‖radialBoundedMultiplier (radialTestBoundedContinuous φ)
          (radialBoundedMultiplier (radialTestBoundedContinuous φ) (u : RadialL2))‖ +
        ‖radialBoundedMultiplier (radialTestBoundedContinuous φ) (u : RadialL2)‖ ^ 2 +
        4 * ‖radialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ)) (u : RadialL2)‖ ^ 2 := by
  let A := closedFactor ℓ k hℓ
  let D := closedFactor ℓ 0 hℓ
  let Φ := radialBoundedMultiplier (radialTestBoundedContinuous φ)
  let Ψ := radialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ))
  obtain ⟨hua,_,_⟩ := closedRadialLaplacian_factorization ℓ k hℓ u
  have hu := (closedFactor_domain_iff_free ℓ k hℓ _).mp hua
  let uf : D.domain := ⟨(u : RadialL2),hu⟩
  obtain ⟨hca,hE⟩ := closedRadialLaplacian_cutoff_energy ℓ k hℓ φ hφ u
  obtain ⟨hcd,hD⟩ := closedFactor_cutoff_domain_action ℓ 0 hℓ φ uf
  let cf : D.domain := ⟨Φ (u : RadialL2),hcd⟩
  have hF := closedFactor_free_energy_le ℓ k hℓ ⟨Φ (u : RadialL2),hca⟩
  change ‖D cf‖ ^ 2 ≤ ‖A ⟨Φ (u : RadialL2),hca⟩‖ ^ 2 + (1 / 2 : ℝ) * ‖Φ (u : RadialL2)‖ ^ 2 at hF
  change ‖A ⟨Φ (u : RadialL2),hca⟩‖ ^ 2 =
    (⟪closedRadialLaplacian ℓ k hℓ u,Φ (Φ (u : RadialL2))⟫_ℂ).re + ‖Ψ (u : RadialL2)‖ ^ 2 at hE
  have hI : (⟪closedRadialLaplacian ℓ k hℓ u,Φ (Φ (u : RadialL2))⟫_ℂ).re ≤
      ‖closedRadialLaplacian ℓ k hℓ u‖ * ‖Φ (Φ (u : RadialL2))‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hEq : Φ (D uf) = D cf - Ψ (u : RadialL2) := by
    rw [show D cf = Φ (D uf) + Ψ (u : RadialL2) from hD]
    abel
  have hN : ‖Φ (D uf)‖ ^ 2 ≤ 2 * ‖D cf‖ ^ 2 + 2 * ‖Ψ (u : RadialL2)‖ ^ 2 := by
    rw [hEq]
    have hh := norm_sub_le (D cf) (Ψ (u : RadialL2))
    have hp := norm_nonneg (D cf - Ψ (u : RadialL2))
    nlinarith [sq_nonneg (‖D cf‖ - ‖Ψ (u : RadialL2)‖)]
  refine ⟨hu,?_⟩
  change ‖Φ (D uf)‖ ^ 2 ≤ _
  nlinarith

end ArithCoh.Jorgenson.Degeneration.Spin
