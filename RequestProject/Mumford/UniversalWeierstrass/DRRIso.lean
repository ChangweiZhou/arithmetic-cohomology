import RequestProject.Mumford.UniversalWeierstrass.LambdaCompare
import RequestProject.Mumford.UniversalWeierstrass.Var2
import RequestProject.Mumford.UniversalWeierstrass.C2
import RequestProject.Mumford.UniversalWeierstrass.Closing
import RequestProject.Mumford.UniversalWeierstrass.DivisorIdeals
import RequestProject.Infrastructure.LinePowers

/-!
# Deligne–Riemann–Roch for `L = 𝒪(n·O)`: the isomorphism

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §17 and the committed receipt.

**Statement.** For a Weierstrass curve whose discriminant is a non-zero-divisor (for example the
universal curve over `ℤ[a₁, a₂, a₃, a₄, a₆]`), and for every `n ≥ 0`,

  `drrIso n : λ(𝒪(n·O))^{⊗12} ≃ (𝒪(Δ) ⊗ ⟨ω, ω⟩) ⊗ ⟨𝒪(n·O), 𝒪(n·O) ⊗ ω⁻¹⟩^{⊗6}`,

and `drrIso_section`: **`Δ • det^{⊗12} ↦ (c₂-section ⊗ ⟨η, η⟩) ⊗ N_{nO}(e_n ⊗ θ^∨)^{⊗6}`**.

The pieces:
* `𝒪(Δ) := c2Line`, the dual of the localized `c₂` ideal `Fitt₀(π_* O_{Sing})`
  (`C2.lean`). It is defined without the discriminant. `c2Ideal_eq` identifies it with `(Δ)`.
* `λ(𝒪)^{⊗12} ≅ 𝒪(Δ)` is the Mumford isomorphism (`Lambda.lean`, `Closing.lean`), transported to
  the twisted model by `lam0Equiv` (`LambdaCompare.lean`). The Mumford section goes to the
  canonical section of `𝒪(Δ)` (`mumC2_section`).
* `λ(L)^{⊗2} ≅ λ(𝒪)^{⊗2} ⊗ ⟨L, L ⊗ ω⁻¹⟩` is VAR2 (`var2Iso`, `Var2.lean`), built from the
  restriction sequences `0 → L(−O) → L → L|_O → 0`.
* `⟨ω, ω⟩`. The invariant differential `η` trivializes `ω` on the curve (`omega_trivialization`),
  so `ω = 𝒪(div η)` with `div η = ∅`. In the norm convention `⟨ω, ω⟩ = N_∅(ω|_∅)` (`ωωLine`), which
  is canonically trivial with generator `⟨η, η⟩ = N_∅(η)` (`ωωGen`, `omega_omega_trivial`). This is the genus-one fact
  `deg ω = 0`. The Deligne pairing with an arbitrary first slot is not constructed here.
* The remaining isomorphisms only regroup tensor powers of lines (`drrAssemble`,
  `Infrastructure/LinePowers.lean`; compare `powPowEquiv` in `Var2.lean`).
-/

noncomputable section

open Module TensorProduct PiTensorProduct

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 4000000

namespace ArithCoh.UniversalWeierstrass

open ArithCoh.Infrastructure

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-! ### `𝒪(Δ)` -/

section Disc

variable {W} (hΔ : W.Δ ∈ nonZeroDivisors k)

/-- `k ≅ (Δ)`, `c ↦ c Δ`. -/
def deltaIdealEquiv : k ≃ₗ[k] Ideal.span {W.Δ} :=
  (LinearEquiv.ofInjective (LinearMap.toSpanSingleton k k W.Δ) (by
    intro a b h
    have h' : (a - b) * W.Δ = 0 := by
      simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul] at h
      rw [sub_mul, h, sub_self]
    exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff_right.mp hΔ) _ h'))).trans
    (LinearEquiv.ofEq _ _ (LinearMap.span_singleton_eq_range k k W.Δ).symm)

include hΔ in
lemma deltaIdealEquiv_apply (c : k) : (deltaIdealEquiv hΔ c : k) = c * W.Δ := rfl

/-- `𝒪(div Δ) ≅ 𝒪_S`, its canonical section going to `Δ`. -/
def discEquiv : discLine W ≃ₗ[k] k :=
  (deltaIdealEquiv hΔ).dualMap.trans (LinearMap.ringLmapEquivSelf k k k)

lemma discEquiv_section : discEquiv hΔ (discSection W) = W.Δ := by
  show ((deltaIdealEquiv hΔ 1 : Ideal.span {W.Δ}) : k) = W.Δ
  rw [deltaIdealEquiv_apply, one_mul]

/-- **Mumford's isomorphism in the twisted model**, landing in `𝒪(Δ) = ⟨c₂(T)⟩`:
`λ(𝒪)^{⊗12} ≃ c2Line`. -/
def mumC2 : ⨂[k]^12 (lam W 0) ≃ₗ[k] c2Line W :=
  (lam0Pow12Equiv W).trans <| (lambdaPow12Equiv W).trans <| (discEquiv hΔ).symm.trans
    (c2LineEquiv W).symm

/-- **The Mumford section goes to the canonical section of `𝒪(Δ)_{c₂}`.** -/
theorem mumC2_section :
    mumC2 hΔ (W.Δ • PiTensorProduct.tprod k (fun _ => lamGen0 W)) = c2Section W := by
  rw [mumC2, LinearEquiv.trans_apply, lam0Pow12_mumford, LinearEquiv.trans_apply, mumford_iso,
    LinearEquiv.trans_apply, (LinearEquiv.symm_apply_eq _).mpr (discEquiv_section hΔ).symm,
    (LinearEquiv.symm_apply_eq _).mpr (c2LineEquiv_section W).symm]

end Disc

/-! ### `⟨ω, ω⟩` -/

/-- `⟨ω, ω⟩ = N_∅(ω|_∅)`, using `ω = 𝒪(div η)` with `div η = ∅` (`omega_trivialization`,
`DivisorIdeals.lean`). -/
abbrev ωωLine := pairing (emptyDivisor (k := k) (R := ZRing W)) (cotangentDetLine (PZ W))

/-- Its generator `⟨η, η⟩ = N_∅(η)`; it does not depend on the section (`pairingOf_empty`). -/
def ωωGen : ωωLine W := pairingOf (emptyDivisor (k := k) (R := ZRing W)) (ηZ W)

theorem ωωLine_generator (f : ωωLine W) : ∃! c : k, f = c • ωωGen W :=
  pairing_empty_generator (ηZ W) f

/-- The basis `⟨η, η⟩` of `⟨ω, ω⟩`. -/
def ωωBasis : Basis Unit k (ωωLine W) := basisOfUnique (ωωGen W) (ωωLine_generator W)

/-! ### The generators -/

/-- The basis `lamGen0` of `λ(𝒪)`. -/
def lam0Basis : Basis (Fin 1) k (lam W 0) := genBasis (h1bZero W) (h0bZero W)

/-- The basis `lamGen m` of `λ(𝒪((m+1)·O))`. -/
def lamBasis (m : ℕ) : Basis (Fin 1) k (lam W (m + 1)) := genBasis (h1EmptyBasis W m) (h0b W m)

/-- The generator of `λ(𝒪(n·O))`: `lamGen0` for `n = 0`, `lamGen m` for `n = m + 1`. -/
def lamGenN : (n : ℕ) → lam W n
  | 0 => lamGen0 W
  | m + 1 => lamGen W m

/-! ### Assembly -/

section Assembly

variable {W} (hΔ : W.Δ ∈ nonZeroDivisors k)

/-- **DRR for `L = 𝒪((m+1)·O)`**, assembled from VAR2 (`var2Iso`) and Mumford (`mumC2`). -/
def drrIsoSucc (m : ℕ) : ⨂[k]^12 (lam W (m + 1)) ≃ₗ[k]
    (c2Line W ⊗[k] ωωLine W) ⊗[k] ⨂[k]^6 (pairingN W (m + 1)) :=
  drrAssemble (lamBasis W m) (lam0Basis W) (pairingBasis W (m + 1)) (ωωBasis W) (var2Iso W m)
    (mumC2 hΔ)

/-- **DRR for `L = 𝒪`**: Mumford, with the trivial pairing `⟨𝒪, ω⁻¹⟩ = N_{0·O}`. -/
def drrIsoZero : ⨂[k]^12 (lam W 0) ≃ₗ[k]
    (c2Line W ⊗[k] ωωLine W) ⊗[k] ⨂[k]^6 (pairingN W 0) :=
  drrAssembleZero (pairingBasis W 0) (ωωBasis W) (mumC2 hΔ)

/-- **DRR for `L = 𝒪(n·O)`, every `n ≥ 0`:**
`λ(L)^{⊗12} ≃ (𝒪(Δ) ⊗ ⟨ω, ω⟩) ⊗ ⟨L, L ⊗ ω⁻¹⟩^{⊗6}`. -/
def drrIso : (n : ℕ) → ⨂[k]^12 (lam W n) ≃ₗ[k]
    (c2Line W ⊗[k] ωωLine W) ⊗[k] ⨂[k]^6 (pairingN W n)
  | 0 => drrIsoZero hΔ
  | m + 1 => drrIsoSucc hΔ m

lemma lam0Basis_apply (i : Fin 1) : lam0Basis W i = lamGen0 W := genBasis_apply _ _ i

lemma lamBasis_apply (m : ℕ) (i : Fin 1) : lamBasis W m i = lamGen W m := genBasis_apply _ _ i

lemma pairingBasis_apply' (n : ℕ) (u : Unit) : pairingBasis W n u = pairingGen W n :=
  basisOfUnique_apply _ _ u

end Assembly

end ArithCoh.UniversalWeierstrass
