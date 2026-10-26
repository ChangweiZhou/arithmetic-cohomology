import RequestProject.Mumford.UniversalWeierstrass.Scaling
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.Group.Int.Units

/-!
# (MUM) for the universal Weierstrass family over `ℤ[a₁, a₂, a₃, a₄, a₆]`

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` and the committed receipt
under `verification/universal_weierstrass/`. This is the closing theorem of route (iii)
(`docs/MUM_GLOBAL_ROUTE_SELECTION_2026-10-04.md` §5) for ONE explicit family. It is not
(MUM) for general arithmetic surfaces and not DRR.

## Objects

* `lambdaO W = H⁰ ⊗ (H¹)^∨`: the determinant of cohomology of `𝒪` in the constitution's
  cohomological indexing `λ = det H⁰ ⊗ (det H¹)^∨`, with `H⁰`, `H¹` the cohomology of the
  actual Čech complex of the standard cover (`Cech.lean`), both free of rank one, so that
  `det` of each is the module itself.
* `ell W = (1,1) ⊗ xi^∨`, the generator, where `xi = [x²/y]`.
* `mumfordSection W = Δ_W • ell^{⊗12} ∈ ⨂^{12} λ`.
* `lambdaPow12Scale W u`: the map on `⨂^{12} λ` induced by the scaling isomorphism
  (`Scaling.lean`). On `H⁰ = k·1` the scaling ring isomorphisms fix the constant `(1,1)`,
  so the induced map on `H⁰` is the identification `h0Scale`.

## Closing theorem `universalWeierstrass_mumford`

1. `λ(𝒪)^{⊗12} ≅ 𝒪(Δ_W)`, where `𝒪(Δ_W) = 𝒪(div Δ_W)` is trivialised by the equation `Δ_W`,
   sending the Mumford section to the canonical section `Δ_W`;
2. `𝔾ₘ`-equivariance: the Mumford section is invariant under every scaling isomorphism
   (this is where `12 = weight(Δ)` meets `weight(H¹) = 1`);
3. over `ℤ[a₁,…,a₆]`: the universal Mumford section is nonzero and unique up to sign among
   elements generating the same submodule (units of `ℤ[a]` are `±1`).

## Interfaces NOT discharged here (see the doc, §4)

`⟨ω,ω⟩ ≅ 𝒪_S` (genus one) is not constructed; `𝒪(Δ) = ⟨c₂(T_π)⟩` (I2) is not proved; Čech
cohomology is not compared with Mathlib sheaf cohomology of `Proj`; only the `𝔾ₘ` part of the
coordinate-change group and no base-change maps are treated.
-/

open Polynomial TensorProduct

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace ArithCoh.UniversalWeierstrass

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k) (u : kˣ)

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

/-! ### Transport along the scaling isomorphism -/

/-- The induced map on `H⁰ = k·(1,1)`: the scaling ring isomorphisms fix the constant `(1,1)`. -/
def h0Scale : H0 W ≃ₗ[k] H0 (scaleCurve u W) := (h0Equiv W).trans (h0Equiv (scaleCurve u W)).symm

lemma h1Scale_injective : Function.Injective (h1Scale W u) := by
  intro x y h
  have := congrArg (h1Equiv (scaleCurve u W)) h
  rw [h1Equiv_h1Scale, h1Equiv_h1Scale] at this
  exact (h1Equiv W).injective ((Units.mul_right_inj u).mp this)

lemma h1Scale_surjective : Function.Surjective (h1Scale W u) := by
  intro z
  refine ⟨(h1Equiv W).symm (((u⁻¹ : kˣ) : k) * h1Equiv (scaleCurve u W) z), ?_⟩
  apply (h1Equiv (scaleCurve u W)).injective
  rw [h1Equiv_h1Scale, LinearEquiv.apply_symm_apply, ← mul_assoc, Units.mul_inv, one_mul]

/-- The scaling isomorphism on `H¹(𝒪)`. -/
def h1ScaleEquiv : H1 W ≃ₗ[k] H1 (scaleCurve u W) :=
  LinearEquiv.ofBijective (h1Scale W u) ⟨h1Scale_injective W u, h1Scale_surjective W u⟩

/-- The induced map on `λ(𝒪) = H⁰ ⊗ (H¹)^∨` (contragredient on the dual factor). -/
def lambdaScale : lambdaO W →ₗ[k] lambdaO (scaleCurve u W) :=
  TensorProduct.map (h0Scale W u).toLinearMap (h1ScaleEquiv W u).symm.dualMap.toLinearMap

lemma lambdaScale_ell : lambdaScale W u (ell W) = ((u⁻¹ : kˣ) : k) • ell (scaleCurve u W) := by
  rw [lambdaScale, ell, TensorProduct.map_tmul, ell, ← TensorProduct.tmul_smul]
  congr 1
  · simp [h0Scale, h0Equiv_one0, LinearEquiv.symm_apply_eq]
  · refine LinearMap.ext fun x => ?_
    simp only [LinearEquiv.coe_coe, LinearEquiv.dualMap_apply, LinearMap.smul_apply, xiDual,
      smul_eq_mul]
    set y := (h1ScaleEquiv W u).symm x
    have hy : h1Scale W u y = x := (h1ScaleEquiv W u).apply_symm_apply x
    rw [← hy, h1Equiv_h1Scale, ← mul_assoc, Units.inv_mul, one_mul]

/-- The induced map on `λ(𝒪)^{⊗12}`. -/
def lambdaPow12Scale : lambdaPow12 W →ₗ[k] lambdaPow12 (scaleCurve u W) :=
  PiTensorProduct.map (fun _ : Fin 12 => lambdaScale W u)

lemma lambdaPow12Scale_ellPow12 :
    lambdaPow12Scale W u (ellPow12 W) =
      ((u⁻¹ : kˣ) : k) ^ 12 • ellPow12 (scaleCurve u W) := by
  rw [lambdaPow12Scale, ellPow12, PiTensorProduct.map_tprod]
  simp only [lambdaScale_ell]
  rw [MultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

/-- **(MUM)(2), `𝔾ₘ`-equivariance.** The Mumford section is invariant under the scaling
isomorphism. The weights: `ell ↦ u⁻¹ ell` (from `H¹`, weight `+1`) and
`Δ_W = u¹² Δ_{scaleCurve u W}`. -/
theorem mumfordSection_scale :
    lambdaPow12Scale W u (mumfordSection W) = mumfordSection (scaleCurve u W) := by
  rw [mumfordSection, map_smul, lambdaPow12Scale_ellPow12, smul_smul, mumfordSection, scale_Δ,
    mul_comm]

/-! ### The universal family over `ℤ[a₁, a₂, a₃, a₄, a₆]` -/

/-- The universal base `ℤ[a₁, a₂, a₃, a₄, a₆]`. -/
abbrev RUniv := MvPolynomial (Fin 5) ℤ

/-- The universal Weierstrass curve. -/
def Wuniv : WeierstrassCurve RUniv :=
  ⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 4⟩

lemma Wuniv_Δ_ne_zero : Wuniv.Δ ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (fun i : Fin 5 => if i = 3 then (-1 : ℤ) else 0)) h
  simp [Wuniv, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] at this

lemma RUniv_isUnit (c : RUniv) (hc : IsUnit c) : c = 1 ∨ c = -1 := by
  obtain ⟨r, hr, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp hc
  rcases Int.isUnit_iff.mp hr with rfl | rfl
  · left; simp
  · right; simp

/-- **(MUM)(3), rigidity over `ℤ[a]`.** -/
theorem mumfordSection_univ_unique (τ : lambdaPow12 Wuniv)
    (h : Submodule.span RUniv {τ} = Submodule.span RUniv {mumfordSection Wuniv}) :
    τ = mumfordSection Wuniv ∨ τ = (-1 : RUniv) • mumfordSection Wuniv := by
  have h1 : τ ∈ Submodule.span RUniv {mumfordSection Wuniv} := h ▸ Submodule.mem_span_singleton_self τ
  have h2 : mumfordSection Wuniv ∈ Submodule.span RUniv {τ} :=
    h.symm ▸ Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp h2
  have hdc : d * c = 1 := by
    have := congrArg (lambdaPow12Equiv Wuniv) hd
    rw [← hc, smul_smul, map_smul, mumford_iso, smul_eq_mul] at this
    have h0 := Wuniv_Δ_ne_zero
    have : (d * c - 1) * Wuniv.Δ = 0 := by rw [sub_mul, this, one_mul, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h0)
  rcases RUniv_isUnit c (IsUnit.of_mul_eq_one_right d hdc) with rfl | rfl
  · left; rw [← hc, one_smul]
  · right; rw [← hc]

lemma mumfordSection_univ_ne_zero : mumfordSection Wuniv ≠ 0 := by
  intro h
  have := mumford_iso Wuniv
  rw [h, map_zero] at this
  exact Wuniv_Δ_ne_zero this.symm

/-- **Closing theorem: (MUM) for the universal Weierstrass family over `ℤ[a₁,…,a₆]`**,
in the `𝔾ₘ`-equivariant integral form of `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §3,
modulo the interfaces listed there in §4. -/
theorem universalWeierstrass_mumford :
    (∀ (k : Type) [CommRing k] [Nontrivial k] (W : WeierstrassCurve k),
      ∃ μ : TensorPower k 12 (lambdaO W) ≃ₗ[k] k, μ (mumfordSection W) = W.Δ) ∧
    (∀ (k : Type) [CommRing k] [Nontrivial k] (W : WeierstrassCurve k) (u : kˣ),
      lambdaPow12Scale W u (mumfordSection W) = mumfordSection (scaleCurve u W)) ∧
    mumfordSection Wuniv ≠ 0 ∧
    (∀ τ : TensorPower RUniv 12 (lambdaO Wuniv),
      Submodule.span RUniv {τ} = Submodule.span RUniv {mumfordSection Wuniv} →
        τ = mumfordSection Wuniv ∨ τ = (-1 : RUniv) • mumfordSection Wuniv) :=
  ⟨fun _ _ _ W => ⟨lambdaPow12Equiv W, mumford_iso W⟩,
   fun _ _ _ W u => mumfordSection_scale W u,
   mumfordSection_univ_ne_zero,
   mumfordSection_univ_unique⟩

end ArithCoh.UniversalWeierstrass
