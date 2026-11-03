import RequestProject.Deligne.MonogenicBCOverlap

/-!
# `MonoData.cover` commutes with `P1Cover.baseChange` (worker D, MG5)

For `D : MonoData R` and `R → S` (`S` nontrivial), compare C's `D.cover.baseChange S`
(charts `S ⊗ Aᵢ`, MT6b) with `(D.bc S).cover` (charts of the base-changed polynomials):
* **`bcIso0`, `bcIso1`, `bcIso01`**: `S`-algebra isomorphisms of the two charts and the overlap;
* `bcIso0_coord`, `bcIso1_coord`, `bcIso01_coord`: they carry C's coordinates `eBC0/1/01` to the
  power-basis coordinates `e0/1/01` of `D_S` (equalities of coordinate vectors);
* `bc_g`: the transition matrices agree, `g.map lmap = diag(x^{-mi})`;
* **`bc_rho0`, `bc_rho1`**: the isomorphisms intertwine the restriction maps;
* `bc_x0`, `bc_y1`: they send `1 ⊗ x₀ ↦ x₀`, `1 ⊗ y₁ ↦ y₁`.

So the base change of `D.cover` is, up to these isomorphisms (compatible with all `P1Cover`
data), the cover of `D.bc S`. **General.** Not done: transporting `L_u`, `λ`, `⟨,⟩` along this
isomorphism (worker E's base change of `canonBiadd` works on `P1Cover.baseChange` directly).
-/

noncomputable section
open Polynomial TensorProduct
open LaurentPolynomial (T T_add T_zero)
open scoped LaurentPolynomial
universe u

namespace ArithCoh.Deligne.Mgc.MonoData

variable {R : Type u} [CommRing R] (D : MonoData R) (S : Type u) [CommRing S] [Algebra R S]

theorem eBC0_one (a : AdjoinRoot D.F0) : D.cover.eBC0 S (1 ⊗ₜ a) =
    fun j => ((pb D.hF0 D.hd0).equivFun a j).map (algebraMap R S) := by
  funext j
  simp only [LinearEquiv.trans_apply, AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    BC.eP_tmul, one_smul]
  rfl

theorem eBC1_one (a : AdjoinRoot D.F1) : D.cover.eBC1 S (1 ⊗ₜ a) =
    fun j => ((pb D.hF1 D.hd1).equivFun a j).map (algebraMap R S) := by
  funext j
  simp only [LinearEquiv.trans_apply, AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    BC.eP_tmul, one_smul]
  rfl

theorem eBC01_one (a : D.A01) : D.cover.eBC01 S (1 ⊗ₜ a) = fun j : Fin (D.n + 1) =>
    BC.lmap R S (LaurentPolynomial.invert (T ((D.m : ℤ) * (j : ℕ)) * (pb D.hF01 D.hd01).repr a j)) := by
  funext j
  simp only [LinearEquiv.trans_apply, AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    BC.eL_tmul, one_smul]
  rfl

theorem eBC01_y (c : S ⊗[R] D.A01) :
    D.cover.eBC01 S ((1 ⊗ₜ AdjoinRoot.of _ (T 1)) * c) = (T (-1) : S[T;T⁻¹]) • D.cover.eBC01 S c := by
  have h := (D.cover.baseChange S).he01_y c
  have hy : (D.cover.baseChange S).ρ1 (D.cover.baseChange S).y1 =
      (1 ⊗ₜ AdjoinRoot.of (ovP D.F1) (T 1) : S ⊗[R] D.A01) := by
    change Algebra.TensorProduct.map (AlgHom.id S S) D.rho1 (1 ⊗ₜ AdjoinRoot.of _ X) = _
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, rho1_of, toLaurent_X]
  rw [hy] at h
  exact h

theorem eBC01_x (c : S ⊗[R] D.A01) :
    D.cover.eBC01 S ((1 ⊗ₜ AdjoinRoot.of _ (T (-1))) * c) = (T 1 : S[T;T⁻¹]) • D.cover.eBC01 S c := by
  have h := D.cover.heBC01 S c
  have hx : D.cover.ρBC0 S (1 ⊗ₜ D.cover.x0) =
      (1 ⊗ₜ AdjoinRoot.of (ovP D.F1) (T (-1)) : S ⊗[R] D.A01) := by
    change Algebra.TensorProduct.map (AlgHom.id S S) D.rho0 (1 ⊗ₜ AdjoinRoot.of _ X) = _
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, rho0_of, base0_eq, toLaurent_X,
      LaurentPolynomial.invert_T]
  rw [hx] at h
  exact h

variable [Nontrivial S]

/-- Chart `0`: `S ⊗ A₀ ≃ₐ[S] A₀(D_S)`. -/
def bcIso0 : S ⊗[R] D.cover.A0 ≃ₐ[S] (D.bc S).cover.A0 :=
  isoP S D.hF0 D.hd0 (D.cover.eBC0 S) (D.cover.heBC0 S) (D.eBC0_one S)

/-- Chart `∞`: `S ⊗ A₁ ≃ₐ[S] A₁(D_S)`. -/
def bcIso1 : S ⊗[R] D.cover.A1 ≃ₐ[S] (D.bc S).cover.A1 :=
  isoP S D.hF1 D.hd1 (D.cover.eBC1 S) (D.cover.heBC1 S) (D.eBC1_one S)

/-- The overlap: `S ⊗ A₀₁ ≃ₐ[S] A₀₁(D_S)`. -/
def bcIso01 : S ⊗[R] D.cover.A01 ≃ₐ[S] (D.bc S).cover.A01 :=
  isoO S D.hF01 D.hd01 (D.bc S).hF01 (D.bc S).hd01 (D.cover.eBC01 S) (D.eBC01_y S)
    (D.eBC01_x S) (D.eBC01_one S)

theorem bcIso0_coord (a : S ⊗[R] D.cover.A0) :
    (D.bc S).cover.e0 (D.bcIso0 S a) = (D.cover.baseChange S).e0 a :=
  isoP_coord S D.hF0 D.hd0 (D.cover.eBC0 S) (D.cover.heBC0 S) (D.eBC0_one S) a

theorem bcIso1_coord (a : S ⊗[R] D.cover.A1) :
    (D.bc S).cover.e1 (D.bcIso1 S a) = (D.cover.baseChange S).e1 a :=
  isoP_coord S D.hF1 D.hd1 (D.cover.eBC1 S) (D.cover.heBC1 S) (D.eBC1_one S) a

theorem bcIso01_coord (c : S ⊗[R] D.cover.A01) :
    (D.bc S).cover.e01 (D.bcIso01 S c) = (D.cover.baseChange S).e01 c := by
  funext j
  have h := congrFun (isoO_coord S D.hF01 D.hd01 (D.bc S).hF01 (D.bc S).hd01 (D.cover.eBC01 S)
    (D.eBC01_y S) (D.eBC01_x S) (D.eBC01_one S) c) j
  change LaurentPolynomial.invert (T _ * (pb _ _).repr _ j) = _
  rw [← Module.Basis.equivFun_apply]
  erw [h]
  change LaurentPolynomial.invert (T _ * (T _ * LaurentPolynomial.invert _)) = _
  rw [← mul_assoc, ← T_add, show ((D.bc S).m : ℤ) * (j : ℕ) + -((D.m : ℤ) * (j : ℕ)) = 0 from
    add_neg_cancel _, T_zero, one_mul, LaurentPolynomial.involutive_invert]
  rfl


theorem bc_g : (D.cover.baseChange S).g = (D.bc S).cover.g := by
  change D.gM.map (BC.lmap R S) = (D.bc S).gM
  rw [gM, gM, Matrix.diagonal_map (map_zero _)]
  congr 1; funext i; exact lmap_T _

/-- **Base change commutes with `cover`, chart `0`**: `bcIso01 ∘ (id ⊗ ρ₀) = ρ₀(D_S) ∘ bcIso0`. -/
theorem bc_rho0 (a : S ⊗[R] D.cover.A0) :
    D.bcIso01 S ((D.cover.baseChange S).ρ0 a) = (D.bc S).cover.ρ0 (D.bcIso0 S a) := by
  apply (D.bc S).cover.e01.injective
  rw [bcIso01_coord, (D.cover.baseChange S).hr0, (D.bc S).cover.hr0, bcIso0_coord]
  rfl

/-- **Base change commutes with `cover`, chart `∞`**. -/
theorem bc_rho1 (a : S ⊗[R] D.cover.A1) :
    D.bcIso01 S ((D.cover.baseChange S).ρ1 a) = (D.bc S).cover.ρ1 (D.bcIso1 S a) := by
  apply (D.bc S).cover.e01.injective
  rw [bcIso01_coord, (D.cover.baseChange S).hr1, (D.bc S).cover.hr1, bcIso1_coord, bc_g]
  rfl

theorem bc_x0 : D.bcIso0 S (D.cover.baseChange S).x0 = (D.bc S).cover.x0 := by
  apply (D.bc S).cover.e0.injective
  rw [bcIso0_coord, ← mul_one (D.cover.baseChange S).x0, (D.cover.baseChange S).he0,
    ← mul_one (D.bc S).cover.x0, (D.bc S).cover.he0, ← bcIso0_coord, map_one]

theorem bc_y1 : D.bcIso1 S (D.cover.baseChange S).y1 = (D.bc S).cover.y1 := by
  apply (D.bc S).cover.e1.injective
  rw [bcIso1_coord, ← mul_one (D.cover.baseChange S).y1, (D.cover.baseChange S).he1,
    ← mul_one (D.bc S).cover.y1, (D.bc S).cover.he1, ← bcIso1_coord, map_one]

end ArithCoh.Deligne.Mgc.MonoData
