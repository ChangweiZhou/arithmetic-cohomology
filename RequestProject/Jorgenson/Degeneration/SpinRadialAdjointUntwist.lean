module
public import RequestProject.Jorgenson.Degeneration.SpinRadialFactorUntwist

/-! # Exact full adjoint domains under the actual bounded connection -/
@[expose] public noncomputable section
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin
variable (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
local notation "A" => closedFactor ℓ k hℓ
local notation "D" => closedFactor ℓ 0 hℓ
local notation "W" => superpotentialMultiplier ℓ k hℓ

theorem spinAdjoint_free_pair (u : (A).adjoint.domain) (v : (D).domain) :
    ⟪(A).adjoint u + W (u : RadialL2), (v : RadialL2)⟫_ℂ =
      ⟪(u : RadialL2), D v⟫_ℂ := by
  let vo : (A).domain := ⟨(v : RadialL2), (closedFactor_domain_iff_free ℓ k hℓ _).mpr v.property⟩
  have he : A vo = D v - W (v : RadialL2) := closedFactor_action_free ℓ k hℓ vo
  have hh := LinearPMap.adjoint_isFormalAdjoint (closedFactor_denseDomain ℓ k hℓ) u vo
  rw [he, inner_sub_right] at hh
  rw [inner_add_left, superpotentialMultiplier_symmetric, hh]
  change (⟪(u : RadialL2), D v⟫_ℂ - ⟪(u : RadialL2), W (v : RadialL2)⟫_ℂ) +
    ⟪(u : RadialL2), W (v : RadialL2)⟫_ℂ = _
  exact sub_add_cancel _ _

theorem freeAdjoint_spin_pair (u : (D).adjoint.domain) (v : (A).domain) :
    ⟪(D).adjoint u - W (u : RadialL2), (v : RadialL2)⟫_ℂ =
      ⟪(u : RadialL2), A v⟫_ℂ := by
  let vf : (D).domain := ⟨(v : RadialL2), (closedFactor_domain_iff_free ℓ k hℓ _).mp v.property⟩
  have he : A v = D vf - W (v : RadialL2) := closedFactor_action_free ℓ k hℓ v
  rw [he, inner_sub_left, inner_sub_right, superpotentialMultiplier_symmetric]
  rw [LinearPMap.adjoint_isFormalAdjoint (closedFactor_denseDomain ℓ 0 hℓ) u vf]

/-- The genuine Hilbert adjoint has the same complete domain as the free adjoint. -/
theorem closedFactor_adjoint_domain_iff_free (u : RadialL2) :
    u ∈ (A).adjoint.domain ↔ u ∈ (D).adjoint.domain := by
  constructor
  · intro hu
    exact LinearPMap.mem_adjoint_domain_of_exists («T» := D) u
      ⟨(A).adjoint ⟨u, hu⟩ + W u, spinAdjoint_free_pair ℓ k hℓ ⟨u, hu⟩⟩
  · intro hu
    exact LinearPMap.mem_adjoint_domain_of_exists («T» := A) u
      ⟨(D).adjoint ⟨u, hu⟩ - W u, freeAdjoint_spin_pair ℓ k hℓ ⟨u, hu⟩⟩

theorem closedFactor_adjoint_action_free (u : (A).adjoint.domain) :
    (A).adjoint u =
      (D).adjoint ⟨(u : RadialL2), (closedFactor_adjoint_domain_iff_free ℓ k hℓ _).mp u.property⟩ -
        W (u : RadialL2) :=
  LinearPMap.adjoint_apply_eq (closedFactor_denseDomain ℓ k hℓ) u
    (freeAdjoint_spin_pair ℓ k hℓ
      ⟨(u : RadialL2), (closedFactor_adjoint_domain_iff_free ℓ k hℓ _).mp u.property⟩)

end ArithCoh.Jorgenson.Degeneration.Spin
