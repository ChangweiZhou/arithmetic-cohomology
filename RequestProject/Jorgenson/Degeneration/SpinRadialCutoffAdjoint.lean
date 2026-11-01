module
public import RequestProject.Jorgenson.Degeneration.SpinRadialCutoffGraph
public import RequestProject.Jorgenson.Degeneration.SpinRadialMultiplierPairing

/-! Cutoff multiplication on the genuine Hilbert adjoint domain, obtained
by testing the original closed factor Leibniz identity. -/
@[expose] public noncomputable section
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem closedFactor_adjoint_cutoff_domain_action (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    (φ : RadialTest)
    (hφ : star (radialTestBoundedContinuous φ) = radialTestBoundedContinuous φ)
    (hφ' : star (radialTestBoundedContinuous (testDeriv φ)) =
      radialTestBoundedContinuous (testDeriv φ))
    (u : (closedFactor ℓ k hℓ).adjoint.domain) :
    ∃ hd : radialBoundedMultiplier (radialTestBoundedContinuous φ) (u : RadialL2) ∈
        (closedFactor ℓ k hℓ).adjoint.domain,
      (closedFactor ℓ k hℓ).adjoint
        ⟨radialBoundedMultiplier (radialTestBoundedContinuous φ) (u : RadialL2),hd⟩ =
      radialBoundedMultiplier (radialTestBoundedContinuous φ) ((closedFactor ℓ k hℓ).adjoint u) -
        radialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ)) (u : RadialL2) := by
  let A := closedFactor ℓ k hℓ
  let Φ := radialBoundedMultiplier (radialTestBoundedContinuous φ)
  let Ψ := radialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ))
  have hp (v : A.domain) :
      ⟪Φ (A.adjoint u) - Ψ (u : RadialL2),(v : RadialL2)⟫_ℂ =
        ⟪Φ (u : RadialL2),A v⟫_ℂ := by
    obtain ⟨hv,he⟩ := closedFactor_cutoff_domain_action ℓ k hℓ φ v
    have hi := LinearPMap.adjoint_isFormalAdjoint (closedFactor_denseDomain ℓ k hℓ)
      u ⟨Φ (v : RadialL2),hv⟩
    rw [he,inner_add_right] at hi
    rw [inner_sub_left,
      radialBoundedMultiplier_real_pair _ hφ,
      radialBoundedMultiplier_real_pair _ hφ',
      radialBoundedMultiplier_real_pair _ hφ]
    exact sub_eq_iff_eq_add.mpr hi
  have hd : Φ (u : RadialL2) ∈ A.adjoint.domain :=
    LinearPMap.mem_adjoint_domain_of_exists («T» := A) _ ⟨_,hp⟩
  exact ⟨hd,LinearPMap.adjoint_apply_eq (closedFactor_denseDomain ℓ k hℓ) _ hp⟩

end ArithCoh.Jorgenson.Degeneration.Spin
