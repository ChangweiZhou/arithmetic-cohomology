module
public import RequestProject.Jorgenson.Degeneration.SpinRadialCutoffLaplacian
public import RequestProject.Jorgenson.Degeneration.SpinRadialLaplacianPerturbation

/-! Genuine cutoff domain and commutator for the original spin radial Laplacian. -/
@[expose] public noncomputable section
open MeasureTheory Filter
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem radialPotentialMultiplier_cutoff_comm (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    (φ : RadialTest) (u : RadialL2) :
    radialPotentialMultiplier ℓ k hℓ
      (radialBoundedMultiplier (radialTestBoundedContinuous φ) u) =
      radialBoundedMultiplier (radialTestBoundedContinuous φ) (radialPotentialMultiplier ℓ k hℓ u) := by
  apply Lp.ext
  filter_upwards [radialPotentialMultiplier_ae ℓ k hℓ
      (radialBoundedMultiplier (radialTestBoundedContinuous φ) u),
    radialBoundedMultiplier_ae (radialTestBoundedContinuous φ) u,
    radialBoundedMultiplier_ae (radialTestBoundedContinuous φ) (radialPotentialMultiplier ℓ k hℓ u),
    radialPotentialMultiplier_ae ℓ k hℓ u] with r h1 h2 h3 h4
  rw [h1,h2,h3,h4]
  ring

theorem closedSpinLaplacian_cutoff_domain_action (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    (φ : RadialTest)
    (hφ : star (radialTestBoundedContinuous φ) = radialTestBoundedContinuous φ)
    (hφ' : star (radialTestBoundedContinuous (testDeriv φ)) =
      radialTestBoundedContinuous (testDeriv φ))
    (u : (closedRadialLaplacian ℓ k hℓ).domain) :
    ∃ hu : (u : RadialL2) ∈ (closedFactor ℓ 0 hℓ).domain,
    ∃ hc : radialBoundedMultiplier (radialTestBoundedContinuous φ) (u : RadialL2) ∈
        (closedRadialLaplacian ℓ k hℓ).domain,
      closedRadialLaplacian ℓ k hℓ
        ⟨radialBoundedMultiplier (radialTestBoundedContinuous φ) (u : RadialL2),hc⟩ =
      radialBoundedMultiplier (radialTestBoundedContinuous φ) (closedRadialLaplacian ℓ k hℓ u) -
        (radialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ))
          (closedFactor ℓ 0 hℓ ⟨(u : RadialL2),hu⟩) +
         radialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ))
          (closedFactor ℓ 0 hℓ ⟨(u : RadialL2),hu⟩)) -
        radialBoundedMultiplier (radialTestBoundedContinuous (testDeriv (testDeriv φ))) (u : RadialL2) := by
  obtain ⟨huf,hufEq⟩ := spinLaplacian_free_domain_action ℓ k hℓ u
  let uf : (closedRadialLaplacian ℓ 0 hℓ).domain := ⟨(u : RadialL2),huf⟩
  obtain ⟨hu,hc,hcEq⟩ := closedFreeLaplacian_cutoff_domain_action ℓ hℓ φ hφ hφ' uf
  obtain ⟨hcs,hcsEq⟩ := freeLaplacian_spin_domain_action ℓ k hℓ
    ⟨radialBoundedMultiplier (radialTestBoundedContinuous φ) (u : RadialL2),hc⟩
  refine ⟨hu,hcs,?_⟩
  rw [hcsEq,hcEq,hufEq,map_sub,radialPotentialMultiplier_cutoff_comm]
  abel

end ArithCoh.Jorgenson.Degeneration.Spin
