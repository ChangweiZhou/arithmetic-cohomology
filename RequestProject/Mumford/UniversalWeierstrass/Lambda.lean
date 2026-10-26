import RequestProject.Mumford.UniversalWeierstrass.Cech
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# The determinant of cohomology `λ(𝒪)` of a Weierstrass cubic and the Mumford section

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` and the committed receipt.

* `lambdaO W = H⁰ ⊗ (H¹)^∨`: the determinant of cohomology of `𝒪` in the constitution's
  cohomological indexing `λ = det H⁰ ⊗ (det H¹)^∨`, with `H⁰`, `H¹` the cohomology of the
  actual Čech complex of the standard cover (`Cech.lean`). Both are free of rank one, and the
  determinant of a free rank-one module is the module itself.
* `ell W = (1,1) ⊗ xi^∨`, its generator (`xi = [x²/y]`).
* `mumfordSection W = Δ_W • ell^{⊗12}` in `λ(𝒪)^{⊗12}` (`TensorPower`).
* `mumford_iso`: `λ(𝒪)^{⊗12} ≅ 𝒪(Δ_W)`, where `𝒪(Δ_W) = 𝒪(div Δ_W)` is trivialised by the
  equation `Δ_W`; the Mumford section goes to the canonical section `Δ_W`.
-/

open Polynomial TensorProduct

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace ArithCoh.UniversalWeierstrass

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-! ### The determinant line -/

/-- `λ(𝒪) = det H⁰ ⊗ (det H¹)^∨` (cohomological indexing; both are free of rank one). -/
abbrev lambdaO := H0 W ⊗[k] Module.Dual k (H1 W)

/-- The dual generator `xi^∨ ∈ (H¹)^∨`. -/
def xiDual : Module.Dual k (H1 W) := (h1Equiv W).toLinearMap

/-- The generator `(1,1) ⊗ xi^∨` of `λ(𝒪)`. -/
def ell : lambdaO W := one0 W ⊗ₜ xiDual W

/-- `λ(𝒪) ≅ k`, sending `ell` to `1`. -/
def lambdaEquiv : lambdaO W ≃ₗ[k] k :=
  (TensorProduct.congr (h0Equiv W)
      ((h1Equiv W).symm.dualMap.trans (LinearMap.ringLmapEquivSelf k k k))).trans
    (TensorProduct.lid k k)

lemma lambdaEquiv_ell : lambdaEquiv W (ell W) = 1 := by
  simp [lambdaEquiv, ell, xiDual, h0Equiv_one0, LinearEquiv.dualMap_apply]

/-- The basis `{ell}` of `λ(𝒪)`. -/
def lambdaBasis : Module.Basis Unit k (lambdaO W) :=
  (Module.Basis.singleton Unit k).map (lambdaEquiv W).symm

lemma lambdaBasis_apply (i : Unit) : lambdaBasis W i = ell W := by
  rw [lambdaBasis, Module.Basis.map_apply, Module.Basis.singleton_apply,
    LinearEquiv.symm_apply_eq, lambdaEquiv_ell]

/-- The twelfth tensor power `λ(𝒪)^{⊗12}`. -/
abbrev lambdaPow12 := TensorPower k 12 (lambdaO W)

/-- `ell^{⊗12}`. -/
def ellPow12 : lambdaPow12 W := PiTensorProduct.tprod k (fun _ : Fin 12 => ell W)

/-- **The Mumford section** `Δ_W • ell^{⊗12}` of `λ(𝒪)^{⊗12}`. -/
def mumfordSection : lambdaPow12 W := W.Δ • ellPow12 W

/-- The basis `{ell^{⊗12}}` of `λ(𝒪)^{⊗12}`. -/
def lambdaPow12Basis : Module.Basis (Fin 12 → Unit) k (lambdaPow12 W) :=
  Basis.piTensorProduct (fun _ : Fin 12 => lambdaBasis W)

/-- `λ(𝒪)^{⊗12} ≅ k`, sending `ell^{⊗12}` to `1`. -/
def lambdaPow12Equiv : lambdaPow12 W ≃ₗ[k] k :=
  (lambdaPow12Basis W).equivFun.trans (LinearEquiv.funUnique (Fin 12 → Unit) k k)

lemma lambdaPow12Equiv_ellPow12 : lambdaPow12Equiv W (ellPow12 W) = 1 := by
  have : ellPow12 W = lambdaPow12Basis W default := by
    rw [lambdaPow12Basis, Basis.piTensorProduct_apply, ellPow12]
    simp only [lambdaBasis_apply]
  rw [this, lambdaPow12Equiv, LinearEquiv.trans_apply, Module.Basis.equivFun_apply,
    Module.Basis.repr_self, LinearEquiv.funUnique_apply]
  simp

/-- **(MUM)(1)**: `λ(𝒪)^{⊗12} ≅ 𝒪(Δ_W)` with `𝒪(Δ_W)` trivialised by `Δ_W`; the Mumford section
goes to the canonical section `Δ_W`. -/
theorem mumford_iso : lambdaPow12Equiv W (mumfordSection W) = W.Δ := by
  rw [mumfordSection, map_smul, lambdaPow12Equiv_ellPow12, smul_eq_mul, mul_one]

end ArithCoh.UniversalWeierstrass
