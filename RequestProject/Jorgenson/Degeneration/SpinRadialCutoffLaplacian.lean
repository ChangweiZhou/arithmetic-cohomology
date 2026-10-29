module
public import RequestProject.Jorgenson.Degeneration.SpinRadialCutoffAdjoint
public import RequestProject.Jorgenson.Degeneration.SpinRadialSmoothLaplacian

/-! Exact cutoff commutator on the original free radial Laplacian domain. -/
@[expose] public noncomputable section
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem closedFreeLaplacian_cutoff_domain_action (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    (φ : RadialTest)
    (hφ : star (radialTestBoundedContinuous φ) = radialTestBoundedContinuous φ)
    (hφ' : star (radialTestBoundedContinuous (testDeriv φ)) =
      radialTestBoundedContinuous (testDeriv φ))
    (u : (closedRadialLaplacian ℓ 0 hℓ).domain) :
    ∃ hu : (u : RadialL2) ∈ (closedFactor ℓ 0 hℓ).domain,
    ∃ hc : radialBoundedMultiplier (radialTestBoundedContinuous φ) (u : RadialL2) ∈
        (closedRadialLaplacian ℓ 0 hℓ).domain,
      closedRadialLaplacian ℓ 0 hℓ
        ⟨radialBoundedMultiplier (radialTestBoundedContinuous φ) (u : RadialL2),hc⟩ =
      radialBoundedMultiplier (radialTestBoundedContinuous φ) (closedRadialLaplacian ℓ 0 hℓ u) -
        (radialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ))
          (closedFactor ℓ 0 hℓ ⟨(u : RadialL2),hu⟩) +
         radialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ))
          (closedFactor ℓ 0 hℓ ⟨(u : RadialL2),hu⟩)) -
        radialBoundedMultiplier (radialTestBoundedContinuous (testDeriv (testDeriv φ))) (u : RadialL2) := by
  let D := closedFactor ℓ 0 hℓ
  let Φ := radialBoundedMultiplier (radialTestBoundedContinuous φ)
  let Ψ := radialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ))
  let Ω := radialBoundedMultiplier (radialTestBoundedContinuous (testDeriv (testDeriv φ)))
  obtain ⟨hu,hdu,heL⟩ := closedRadialLaplacian_factorization ℓ 0 hℓ u
  let uf : D.domain := ⟨(u : RadialL2),hu⟩
  obtain ⟨hc,hcA⟩ := closedFactor_cutoff_domain_action ℓ 0 hℓ φ uf
  let cu : D.domain := ⟨Φ (u : RadialL2),hc⟩
  obtain ⟨hca,hcaEq⟩ := closedFactor_adjoint_cutoff_domain_action ℓ 0 hℓ φ hφ hφ' ⟨D uf,hdu⟩
  obtain ⟨hc',hc'A⟩ := closedFactor_cutoff_domain_action ℓ 0 hℓ (testDeriv φ) uf
  let v : D.domain := ⟨Ψ (u : RadialL2),hc'⟩
  have hv := closedFree_mem_adjoint ℓ hℓ v
  let z := D.adjoint ⟨Φ (D uf),hca⟩ + D.adjoint ⟨Ψ (u : RadialL2),hv⟩
  have hp (w : D.domain) : ⟪z,(w : RadialL2)⟫_ℂ = ⟪D cu,D w⟫_ℂ := by
    dsimp only [z]
    rw [inner_add_left,
      LinearPMap.adjoint_isFormalAdjoint (closedFactor_denseDomain ℓ 0 hℓ),
      LinearPMap.adjoint_isFormalAdjoint (closedFactor_denseDomain ℓ 0 hℓ),
      ← inner_add_left]
    rw [show D cu = Φ (D uf) + Ψ (u : RadialL2) from hcA]
  have hdc : D cu ∈ D.adjoint.domain :=
    LinearPMap.mem_adjoint_domain_of_exists («T» := D) _ ⟨z,hp⟩
  have hze : D.adjoint ⟨D cu,hdc⟩ = z :=
    LinearPMap.adjoint_apply_eq (closedFactor_denseDomain ℓ 0 hℓ) _ hp
  obtain ⟨hcl,hclEq⟩ := factor_composite_mem_laplacianDomain ℓ 0 hℓ cu hdc
  refine ⟨hu,hcl,?_⟩
  rw [hclEq,hze]
  change z = Φ (closedRadialLaplacian ℓ 0 hℓ u) - (Ψ (D uf) + Ψ (D uf)) - Ω (u : RadialL2)
  dsimp only [z]
  have hvEq : D.adjoint ⟨Ψ (u : RadialL2),hv⟩ = -D v :=
    closedFree_adjoint_on_domain ℓ hℓ v
  rw [hcaEq,heL,hvEq]
  change Φ (closedRadialLaplacian ℓ 0 hℓ u) - Ψ (D uf) + -D v = _
  rw [show D v = Ψ (D uf) + Ω (u : RadialL2) from hc'A]
  abel

end ArithCoh.Jorgenson.Degeneration.Spin
