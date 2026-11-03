import RequestProject.Mumford.UniversalWeierstrass.LambdaVar
import RequestProject.Mumford.UniversalWeierstrass.Lambda
import RequestProject.Infrastructure.RankOneDet

/-!
# The two models of `λ(𝒪)` agree

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §17 and the committed receipt.

The Mumford isomorphism (`Lambda.lean`, `Closing.lean`) is stated on
`lambdaO = H⁰ ⊗ (H¹)^∨`. The twisted computations (`LambdaN.lean`, `Var2.lean`) use the
determinant line `lam W 0 = DetLine (H¹(𝒪(0·O))) (H⁰(𝒪(0·O)))`.

* `lam0Equiv : lam W 0 ≃ lambdaO W` is the canonical rank-one identification
  `det F ⊗ (det E)^∨ = F ⊗ E^∨` (`rankOneIso`), followed by the identifications
  `H⁰(𝒪(0·O)) = H⁰(𝒪)` and `H¹(𝒪(0·O)) = H¹(𝒪)` of the Čech complexes (`TwistN.lean`).
* `lam0Equiv_gen`: it does not depend on bases. For all bases `eb`, `fb`,
  `gen eb fb ↦ fb ⊗ eb^∨` transported.
* `lam0Equiv_lamGen0`: **`lamGen0 ↦ ell`**, so `lamGen0^{⊗12} ↦ ell^{⊗12}`, and
  `Δ • lamGen0^{⊗12}` is the Mumford section (`lam0Pow12_mumford`).
-/

noncomputable section

open Module TensorProduct PiTensorProduct

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ArithCoh.UniversalWeierstrass

open ArithCoh.Infrastructure

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

lemma finrank_H0N_zero : finrank k (H0N W 0) = 1 := by
  rw [finrank_H0N]; rfl

instance uniqueH0N0 : Unique (Fin (finrank k (H0N W 0))) := (finCongr (finrank_H0N_zero W)).unique

instance uniqueH1N0 : Unique (Fin (finrank k (H1N W 0))) := (finCongr (finrank_H1N_zero W)).unique

/-- **`lam W 0 ≃ λ(𝒪)`**, canonically. -/
def lam0Equiv : lam W 0 ≃ₗ[k] lambdaO W :=
  (rankOneIso (h1bZero W) (h0bZero W)).trans
    (TensorProduct.congr (h0NZeroEquiv W).symm (h1NZeroEquiv W).symm.dualMap)

/-- **Basis independence of `lam0Equiv`.** -/
theorem lam0Equiv_gen (eb : Basis (Fin (finrank k (H1N W 0))) k (H1N W 0))
    (fb : Basis (Fin (finrank k (H0N W 0))) k (H0N W 0)) :
    lam0Equiv W (gen eb fb) =
      (h0NZeroEquiv W).symm (fb default) ⊗ₜ
        ((eb.coord default) ∘ₗ (h1NZeroEquiv W).symm.toLinearMap) := by
  rw [lam0Equiv, LinearEquiv.trans_apply, rankOneIso_gen, TensorProduct.congr_tmul]
  rfl

lemma h0bZero_default : h0bZero W default = h0NZeroEquiv W (one0 W) := by
  apply h0Val_injective W 0
  rw [h0bZero, Basis.reindex_apply, h0Basis_apply, h0Val_sec]
  have hs : secIdx (((finCongr (finrank_H0N W 0).symm).symm (default : Fin _)) : ℕ) = (0, 0) := by
    rw [show (((finCongr (finrank_H0N W 0).symm).symm (default : Fin _)) : ℕ) = 0 from by
      have := (((finCongr (finrank_H0N W 0).symm).symm (default : Fin _))).isLt
      have h1 : rk 0 = 1 := rfl
      exact Nat.lt_one_iff.mp (h1 ▸ this)]
    rfl
  rw [hs, ovBasis_apply, ovY_zero]
  simp [h0Val_apply, h0NZeroEquiv, one0, cochainEquiv]
  show (1 : OvRing W) = resY W 1
  rw [map_one]

lemma h1bZero_default : h1bZero W default = (h1NZeroEquiv W).symm (xi W) := by
  rw [h1bZero, Basis.reindex_apply, h1NBasis, Basis.map_apply, Basis.singleton_apply,
    LinearEquiv.trans_symm, LinearEquiv.trans_apply]
  congr 1
  rw [LinearEquiv.symm_apply_eq, h1Equiv_xi]

lemma coord_h1bZero_comp : (h1bZero W).coord default ∘ₗ (h1NZeroEquiv W).symm.toLinearMap =
    xiDual W := by
  refine ((Basis.singleton Unit k).map (h1Equiv W).symm).ext fun u => ?_
  have hx : (Basis.singleton Unit k).map (h1Equiv W).symm u = xi W := by
    rw [Basis.map_apply, Basis.singleton_apply, LinearEquiv.symm_apply_eq, h1Equiv_xi]
  rw [hx, LinearMap.comp_apply, LinearEquiv.coe_coe, ← h1bZero_default, Basis.coord_apply,
    Basis.repr_self, Finsupp.single_eq_same, xiDual, LinearEquiv.coe_coe, h1Equiv_xi]

/-- **`lamGen0 ↦ ell`.** -/
theorem lam0Equiv_lamGen0 : lam0Equiv W (lamGen0 W) = ell W := by
  rw [lamGen0, lam0Equiv_gen, h0bZero_default, LinearEquiv.symm_apply_apply, coord_h1bZero_comp]
  rfl

/-- `λ(𝒪)^{⊗12}` in the two models. -/
def lam0Pow12Equiv : ⨂[k]^12 (lam W 0) ≃ₗ[k] lambdaPow12 W :=
  PiTensorProduct.congr fun _ => lam0Equiv W

/-- **`Δ • lamGen0^{⊗12}` is the Mumford section.** -/
theorem lam0Pow12_mumford :
    lam0Pow12Equiv W (W.Δ • PiTensorProduct.tprod k (fun _ => lamGen0 W)) = mumfordSection W := by
  rw [map_smul, lam0Pow12Equiv, PiTensorProduct.congr_tprod]
  simp only [lam0Equiv_lamGen0]
  rfl

end ArithCoh.UniversalWeierstrass
