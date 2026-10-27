import RequestProject.Mumford.UniversalWeierstrass.DRRIso

/-!
# Deligne–Riemann–Roch for `L = 𝒪(n·O)` on the universal Weierstrass family: the sections

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §17 and the committed receipt.

The isomorphism `drrIso` is built in `DRRIso.lean`. Here:
* `drrIso_section`: `Δ • det(L)^{⊗12} ↦ (c₂-section ⊗ ⟨η, η⟩) ⊗ N_{nO}(e_n ⊗ θ^∨)^{⊗6}`;
* `universalWeierstrass_drr`: the statement for the universal curve over `ℤ[a₁, …, a₆]`.
-/

noncomputable section

open Module TensorProduct PiTensorProduct

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace ArithCoh.UniversalWeierstrass

open ArithCoh.Infrastructure

variable {k : Type*} [CommRing k] [Nontrivial k] {W : WeierstrassCurve k}

section Assembly

variable (hΔ : W.Δ ∈ nonZeroDivisors k)

lemma ωωBasis_apply (u : Unit) : ωωBasis W u = ωωGen W := basisOfUnique_apply _ _ u

theorem drrIsoSucc_section (m : ℕ) :
    drrIsoSucc hΔ m (W.Δ • PiTensorProduct.tprod k fun _ => lamGen W m) =
      (c2Section W ⊗ₜ ωωGen W) ⊗ₜ PiTensorProduct.tprod k fun _ => pairingGen W (m + 1) := by
  have hv : var2Iso W m (lamBasis W m default ⊗ₜ lamBasis W m default) =
      (lam0Basis W default ⊗ₜ lam0Basis W default) ⊗ₜ pairingBasis W (m + 1) default := by
    rw [lamBasis_apply, lam0Basis_apply, pairingBasis_apply', var2Iso_gen]
  have hμ : mumC2 hΔ (W.Δ • PiTensorProduct.tprod k fun _ => lam0Basis W default) =
      c2Section W := by
    simp only [lam0Basis_apply]
    exact mumC2_section hΔ
  have h := drrAssemble_apply (lamBasis W m) (lam0Basis W) (pairingBasis W (m + 1)) (ωωBasis W)
    (var2Iso W m) (mumC2 hΔ) W.Δ (c2Section W) hv hμ
  simp only [lamBasis_apply, ωωBasis_apply, pairingBasis_apply'] at h
  exact h

theorem drrIsoZero_section :
    drrIsoZero hΔ (W.Δ • PiTensorProduct.tprod k fun _ => lamGen0 W) =
      (c2Section W ⊗ₜ ωωGen W) ⊗ₜ PiTensorProduct.tprod k fun _ => pairingGen W 0 := by
  have h := drrAssembleZero_apply (pairingBasis W 0) (ωωBasis W) (mumC2 hΔ) _ _ (mumC2_section hΔ)
  simp only [ωωBasis_apply, pairingBasis_apply'] at h
  exact h

/-- **DRR for `L = 𝒪(n·O)`, with the canonical sections**:
`Δ • det(L)^{⊗12} ↦ (c₂-section ⊗ ⟨η, η⟩) ⊗ N_{nO}(e_n ⊗ θ^∨)^{⊗6}`. -/
theorem drrIso_section (n : ℕ) :
    drrIso hΔ n (W.Δ • PiTensorProduct.tprod k fun _ => lamGenN W n) =
      (c2Section W ⊗ₜ ωωGen W) ⊗ₜ PiTensorProduct.tprod k fun _ => pairingGen W n := by
  cases n with
  | zero => exact drrIsoZero_section hΔ
  | succ m => exact drrIsoSucc_section hΔ m

end Assembly

/-! ### The universal family -/

lemma Wuniv_Δ_mem : Wuniv.Δ ∈ nonZeroDivisors RUniv :=
  mem_nonZeroDivisors_of_ne_zero Wuniv_Δ_ne_zero

/-- **DRR for the universal Weierstrass family over `ℤ[a₁, a₂, a₃, a₄, a₆]` and `L = 𝒪(n·O)`.** -/
theorem universalWeierstrass_drr (n : ℕ) :
    ∃ Φ : ⨂[RUniv]^12 (lam Wuniv n) ≃ₗ[RUniv]
        (c2Line Wuniv ⊗[RUniv] ωωLine Wuniv) ⊗[RUniv] ⨂[RUniv]^6 (pairingN Wuniv n),
      Φ (Wuniv.Δ • PiTensorProduct.tprod RUniv fun _ => lamGenN Wuniv n) =
        (c2Section Wuniv ⊗ₜ ωωGen Wuniv) ⊗ₜ
          PiTensorProduct.tprod RUniv fun _ => pairingGen Wuniv n :=
  ⟨drrIso Wuniv_Δ_mem n, drrIso_section Wuniv_Δ_mem n⟩

end ArithCoh.UniversalWeierstrass
