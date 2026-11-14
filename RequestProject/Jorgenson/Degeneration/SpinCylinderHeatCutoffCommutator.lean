module
public import RequestProject.Jorgenson.Degeneration.SpinRadialCutoffSpinLaplacian
public import RequestProject.Jorgenson.Degeneration.SpinCylinderRadialMultiplier
public import RequestProject.Jorgenson.Degeneration.SpinCylinderRadialHeatDerivative

/-! Exact cutoff commutator and produced domain on the SAME full original
cylinder heat, reconstructed from all native radial graph equations. -/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

theorem cylinderHeat_cutoff_commutator (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (φ : RadialTest)
    (hφ : star (radialTestBoundedContinuous φ) = radialTestBoundedContinuous φ)
    (hφ' : star (radialTestBoundedContinuous (testDeriv φ)) =
      radialTestBoundedContinuous (testDeriv φ)) (u : CylinderL2) :
    ∃ hc : cylinderRadialBoundedMultiplier (radialTestBoundedContinuous φ)
        (cylinderHeatPositiveTime ℓ hℓ t u) ∈ (closedCylinderLaplacian ℓ hℓ).domain,
      closedCylinderLaplacian ℓ hℓ
        ⟨cylinderRadialBoundedMultiplier (radialTestBoundedContinuous φ)
          (cylinderHeatPositiveTime ℓ hℓ t u),hc⟩ =
      cylinderRadialBoundedMultiplier (radialTestBoundedContinuous φ)
        (closedCylinderLaplacian ℓ hℓ
          ⟨cylinderHeatPositiveTime ℓ hℓ t u,cylinderHeat_mem_laplacianDomain ℓ hℓ ht u⟩) -
        (cylinderRadialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ))
          (cylinderRadialHeatDerivative ℓ hℓ ht u) +
         cylinderRadialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ))
          (cylinderRadialHeatDerivative ℓ hℓ ht u)) -
        cylinderRadialBoundedMultiplier (radialTestBoundedContinuous (testDeriv (testDeriv φ)))
          (cylinderHeatPositiveTime ℓ hℓ t u) := by
  let H := cylinderHeatPositiveTime ℓ hℓ t u
  let LH := closedCylinderLaplacian ℓ hℓ ⟨H,cylinderHeat_mem_laplacianDomain ℓ hℓ ht u⟩
  let DH := cylinderRadialHeatDerivative ℓ hℓ ht u
  let Φ := cylinderRadialBoundedMultiplier (radialTestBoundedContinuous φ)
  let Ψ := cylinderRadialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ))
  let Ω := cylinderRadialBoundedMultiplier (radialTestBoundedContinuous (testDeriv (testDeriv φ)))
  let v := Φ LH - (Ψ DH + Ψ DH) - Ω H
  have hg : (Φ H,v) ∈ (closedCylinderLaplacian ℓ hℓ).graph := by
    apply cylinder_mode_graph_implies_graph ℓ hℓ
    intro n
    have hn := closedCylinderLaplacian_mode_graph ℓ hℓ
      ⟨H,cylinderHeat_mem_laplacianDomain ℓ hℓ ht u⟩ n
    have hdn := LinearPMap.mem_domain_of_mem_graph hn
    let un : (closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ).domain :=
      ⟨cylinderCoefficientL2 n H,hdn⟩
    have heL : closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ un =
        cylinderCoefficientL2 n LH :=
      (closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ).mem_graph_snd_inj
        ((closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ).mem_graph un) hn rfl
    obtain ⟨hu,hc,he⟩ := closedSpinLaplacian_cutoff_domain_action ℓ (frequency n (1 / 2)) hℓ
      φ hφ hφ' un
    have heD : closedFactor ℓ 0 hℓ ⟨cylinderCoefficientL2 n H,hu⟩ =
        cylinderCoefficientL2 n DH :=
      (closedFactor ℓ 0 hℓ).mem_graph_snd_inj ((closedFactor ℓ 0 hℓ).mem_graph _)
        (cylinderRadialHeatDerivative_original_graph ℓ hℓ ht u n) rfl
    dsimp only [v,Φ,Ψ,Ω]
    simp only [cylinderCoefficientL2_sub,cylinderCoefficientL2_add,
      cylinderRadialBoundedMultiplier_coefficient]
    rw [LinearPMap.mem_graph_iff]
    refine ⟨⟨radialBoundedMultiplier (radialTestBoundedContinuous φ)
      (cylinderCoefficientL2 n H),hc⟩,rfl,?_⟩
    rw [heL] at he
    dsimp only [un] at he
    rw [heD] at he
    exact he
  have hc := LinearPMap.mem_domain_of_mem_graph hg
  exact ⟨hc,(closedCylinderLaplacian ℓ hℓ).mem_graph_snd_inj
    ((closedCylinderLaplacian ℓ hℓ).mem_graph _) hg rfl⟩

end ArithCoh.Jorgenson.Degeneration.Spin
