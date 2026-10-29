module
public import RequestProject.Jorgenson.Degeneration.SpinRadialCutoffGraph
public import RequestProject.Jorgenson.Degeneration.SpinRadialMultiplierPairing
public import RequestProject.Jorgenson.Degeneration.SpinRadialLaplacianIdentification

/-! # Exact original spin cutoff energy identity on the actual operator domain -/
@[expose] public noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin

/-- The Caccioppoli/IMS identity is derived from the SAME original closed
factor, genuine adjoint and actual multiplier action. The cutoff is real. -/
theorem closedRadialLaplacian_cutoff_energy (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (φ : RadialTest)
    (hφ : star (radialTestBoundedContinuous φ) = radialTestBoundedContinuous φ)
    (u : (closedRadialLaplacian ℓ k hℓ).domain) :
    ∃ hd : radialBoundedMultiplier (radialTestBoundedContinuous φ) (u : RadialL2) ∈
        (closedFactor ℓ k hℓ).domain,
      ‖closedFactor ℓ k hℓ
        ⟨radialBoundedMultiplier (radialTestBoundedContinuous φ) (u : RadialL2),hd⟩‖ ^ 2 =
      (⟪closedRadialLaplacian ℓ k hℓ u,
        radialBoundedMultiplier (radialTestBoundedContinuous φ)
          (radialBoundedMultiplier (radialTestBoundedContinuous φ) (u : RadialL2))⟫_ℂ).re +
        ‖radialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ)) (u : RadialL2)‖ ^ 2 := by
  let A := closedFactor ℓ k hℓ
  let Φ := radialBoundedMultiplier (radialTestBoundedContinuous φ)
  let Ψ := radialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ))
  obtain ⟨hu,hdu,he⟩ := closedRadialLaplacian_factorization ℓ k hℓ u
  let ua : A.domain := ⟨(u : RadialL2),hu⟩
  obtain ⟨hcu,hcA⟩ := closedFactor_cutoff_domain_action ℓ k hℓ φ ua
  let cu : A.domain := ⟨Φ (u : RadialL2),hcu⟩
  obtain ⟨hccu,hccA⟩ := closedFactor_cutoff_domain_action ℓ k hℓ φ cu
  let ccu : A.domain := ⟨Φ (Φ (u : RadialL2)),hccu⟩
  have hp := LinearPMap.adjoint_isFormalAdjoint (closedFactor_denseDomain ℓ k hℓ)
    ⟨A ua,hdu⟩ ccu
  rw [he,hccA,hcA] at hp
  change ⟪closedRadialLaplacian ℓ k hℓ u,Φ (Φ (u : RadialL2))⟫_ℂ =
    ⟪A ua,Φ (Φ (A ua) + Ψ (u : RadialL2)) + Ψ (Φ (u : RadialL2))⟫_ℂ at hp
  have hc : Ψ (Φ (u : RadialL2)) = Φ (Ψ (u : RadialL2)) :=
    radialBoundedMultiplier_comm _ _ _
  have hP (v : RadialL2) : ⟪A ua,Φ v⟫_ℂ = ⟪Φ (A ua),v⟫_ℂ :=
    (radialBoundedMultiplier_real_pair _ hφ _ _).symm
  rw [hc,map_add,inner_add_right,inner_add_right] at hp
  simp only [hP] at hp
  refine ⟨hcu,?_⟩
  rw [hcA]
  have hr := congrArg Complex.re hp
  simp only [Complex.add_re] at hr
  have hself : (⟪Φ (A ua),Φ (A ua)⟫_ℂ).re = ‖Φ (A ua)‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [hself] at hr
  rw [@norm_add_sq ℂ]
  change ‖Φ (A ua)‖ ^ 2 + 2 * (⟪Φ (A ua),Ψ (u : RadialL2)⟫_ℂ).re +
    ‖Ψ (u : RadialL2)‖ ^ 2 =
      (⟪closedRadialLaplacian ℓ k hℓ u,Φ (Φ (u : RadialL2))⟫_ℂ).re + ‖Ψ (u : RadialL2)‖ ^ 2
  linarith

end ArithCoh.Jorgenson.Degeneration.Spin
