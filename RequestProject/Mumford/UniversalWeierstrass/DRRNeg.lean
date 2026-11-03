import RequestProject.Mumford.UniversalWeierstrass.DRR
import RequestProject.Mumford.UniversalWeierstrass.Var2Neg

/-!
# Deligne–Riemann–Roch for `L = 𝒪(−m·O)`, `m ≥ 1`

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §33 and the committed receipt.

**Statement.** For a Weierstrass curve whose discriminant is a non-zero-divisor, and every `m ≥ 0`,
with `L = 𝒪(−(m+1)·O)`,

  `drrIsoNeg m : λ(L)^{⊗12} ≃ (𝒪(Δ) ⊗ ⟨ω, ω⟩) ⊗ ⟨L, L ⊗ ω⁻¹⟩^{⊗6}`,

where `⟨L, L ⊗ ω⁻¹⟩ = N_{(m+1)O}((L ⊗ ω⁻¹)|_{(m+1)O})^∨` is the norm-convention pairing with a
negative first slot (`pairNeg`). `drrIsoNeg_section`:
**`Δ • det^{⊗12} ↦ (c₂-section ⊗ ⟨η, η⟩) ⊗ (N_{(m+1)O}(e ⊗ θ^∨)^∨)^{⊗6}`**.

The inputs are VAR2 (`var2Neg`, `Var2Neg.lean`) and Mumford (`mumC2`, `DRRIso.lean`). The
assembly only regroups tensor powers of lines (`drrAssemble`).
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

/-- **DRR for `L = 𝒪(−(m+1)·O)`**, assembled from VAR2 (`var2Neg`) and Mumford (`mumC2`). -/
def drrIsoNeg (m : ℕ) : ⨂[k]^12 (lamNeg W (m + 1)) ≃ₗ[k]
    (c2Line W ⊗[k] ωωLine W) ⊗[k] ⨂[k]^6 (pairNeg W m) :=
  drrAssemble (lamNegBasis W (by omega : 1 ≤ m + 1)) (lam0Basis W) (pairNegBasis W m) (ωωBasis W)
    (var2Neg W m) (mumC2 hΔ)

lemma lamNegBasis_apply (m : ℕ) (hm : 1 ≤ m) (i : Fin 1) : lamNegBasis W hm i = lamNegGen W hm :=
  genBasis_apply _ _ i

/-- **The canonical sections correspond**:
`Δ • det(L)^{⊗12} ↦ (c₂-section ⊗ ⟨η, η⟩) ⊗ (N_{(m+1)O}(e ⊗ θ^∨)^∨)^{⊗6}`. -/
theorem drrIsoNeg_section (m : ℕ) :
    drrIsoNeg hΔ m (W.Δ • PiTensorProduct.tprod k fun _ => lamNegGen W (by omega : 1 ≤ m + 1)) =
      (c2Section W ⊗ₜ ωωGen W) ⊗ₜ PiTensorProduct.tprod k fun _ => pairNegBasis W m () := by
  have hv : var2Neg W m (lamNegBasis W (by omega : 1 ≤ m + 1) default ⊗ₜ
      lamNegBasis W (by omega : 1 ≤ m + 1) default) =
      (lam0Basis W default ⊗ₜ lam0Basis W default) ⊗ₜ pairNegBasis W m default := by
    rw [lamNegBasis_apply, lam0Basis_apply, var2Neg_gen]
  have hμ : mumC2 hΔ (W.Δ • PiTensorProduct.tprod k fun _ => lam0Basis W default) =
      c2Section W := by
    simp only [lam0Basis_apply]
    exact mumC2_section hΔ
  have h := drrAssemble_apply (lamNegBasis W (by omega : 1 ≤ m + 1)) (lam0Basis W)
    (pairNegBasis W m) (ωωBasis W) (var2Neg W m) (mumC2 hΔ) W.Δ (c2Section W) hv hμ
  simp only [lamNegBasis_apply, ωωBasis_apply] at h
  exact h

end Assembly

/-- **DRR for `L = 𝒪(−(m+1)·O)` on the universal Weierstrass family over `ℤ[a₁, …, a₆]`.** -/
theorem universalWeierstrass_drr_neg (m : ℕ) :
    ∃ Φ : ⨂[RUniv]^12 (lamNeg Wuniv (m + 1)) ≃ₗ[RUniv]
        (c2Line Wuniv ⊗[RUniv] ωωLine Wuniv) ⊗[RUniv] ⨂[RUniv]^6 (pairNeg Wuniv m),
      Φ (Wuniv.Δ • PiTensorProduct.tprod RUniv fun _ => lamNegGen Wuniv (by omega : 1 ≤ m + 1)) =
        (c2Section Wuniv ⊗ₜ ωωGen Wuniv) ⊗ₜ
          PiTensorProduct.tprod RUniv fun _ => pairNegBasis Wuniv m () :=
  ⟨drrIsoNeg Wuniv_Δ_mem m, drrIsoNeg_section Wuniv_Δ_mem m⟩

end ArithCoh.UniversalWeierstrass
