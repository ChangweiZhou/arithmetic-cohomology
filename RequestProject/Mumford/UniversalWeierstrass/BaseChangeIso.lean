import RequestProject.Mumford.UniversalWeierstrass.BaseChange
import Mathlib.RingTheory.TensorProduct.Free

/-!
# The base-change isomorphism `k' ⊗ λ(W) ≅ λ(W_{k'})` on the determinant line

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` and the committed receipt.

For a `k`-algebra `k'` and `W' = W.baseChange k'`:

* `zBC`: the actual base-change map of affine charts; `h0BC`: the induced map on `H⁰`,
  characterised by `h0BC_chart` (`(h0BC x)|_{D₊Z} = zBC (x|_{D₊Z})`);
* `h1BC` (`BaseChange.lean`): the base-change map of Čech complexes on `H¹`;
* `dualBC φ`: the functional on `H¹(W')` characterised by `dualBC φ (h1BC x) = φ x`
  (`dualBC_spec`). It is unique (`dualBC_unique`).

`lambdaBCIso : k' ⊗[k] λ(W) ≃ₗ[k'] λ(W')` is an isomorphism of free rank-one `k'`-modules. It is
determined by `lambdaBCIso_tmul`: `1 ⊗ (h ⊗ φ) ↦ h0BC h ⊗ dualBC φ`, i.e. it is the map induced
on `H⁰ ⊗ (H¹)^∨` by the base-change maps of Čech complexes. The same holds for `λ^{⊗12}`
(`lambdaPow12BCIso_tprod`), and `1 ⊗ mumfordSection W ↦ mumfordSection W'`
(`lambdaPow12BCIso_mumfordSection`).
-/

open Polynomial TensorProduct

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace ArithCoh.UniversalWeierstrass

variable {k k' : Type*} [CommRing k] [Nontrivial k] [CommRing k'] [Nontrivial k'] [Algebra k k']
  (W : WeierstrassCurve k)

/-! ### Charts and `H⁰` -/

lemma zPoly_map (f : k →+* k') :
    (zPoly W).map (Polynomial.mapRingHom f) = zPoly (W.map f) := by
  simp [zPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C]

lemma zBC_eval₂_root :
    (zPoly W).eval₂ ((AdjoinRoot.of (zPoly (W.baseChange k'))).comp
      (Polynomial.mapRingHom (algebraMap k k'))) (AdjoinRoot.root _) = 0 := by
  rw [← Polynomial.eval₂_map, zPoly_map]
  exact AdjoinRoot.eval₂_root _

/-- The base-change map of affine charts `O(D₊Z)_W → O(D₊Z)_{W'}`. -/
def zBC : ZRing W →+* ZRing (W.baseChange k') :=
  AdjoinRoot.lift _ (AdjoinRoot.root _) (zBC_eval₂_root (k' := k') W)

lemma zBC_alg (c : k) :
    zBC (k' := k') W (algebraMap k _ c) = algebraMap k' _ (algebraMap k k' c) := by
  rw [show algebraMap k (ZRing W) c = AdjoinRoot.of _ (C c) from rfl, zBC, AdjoinRoot.lift_of,
    RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
  rfl

lemma eq_smul_one0 (x : H0 W) : x = h0Equiv W x • one0 W := by
  apply (h0Equiv W).injective
  rw [map_smul, h0Equiv_one0, smul_eq_mul, mul_one]

/-- The base-change map on `H⁰` (semilinear over `k → k'`). -/
def h0BC : H0 W →ₛₗ[algebraMap k k'] H0 (W.baseChange k') where
  toFun x := algebraMap k k' (h0Equiv W x) • one0 (W.baseChange k')
  map_add' x y := by rw [map_add, map_add, add_smul]
  map_smul' c x := by rw [map_smul, smul_eq_mul, map_mul, mul_smul]

/-- `h0BC` is induced by the chart map `zBC`. -/
theorem h0BC_chart (x : H0 W) : (h0BC (k' := k') W x).1.1 = zBC W x.1.1 := by
  conv_rhs => rw [eq_smul_one0 W x]
  show algebraMap k k' (h0Equiv W x) • (1 : ZRing (W.baseChange k')) =
    zBC W (h0Equiv W x • (1 : ZRing W))
  rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one, zBC_alg]

lemma h0BC_one0 : h0BC (k' := k') W (one0 W) = one0 (W.baseChange k') := by
  simp [h0BC, h0Equiv_one0]

/-! ### The dual of `H¹` -/

lemma eq_smul_xi (x : H1 W) : x = h1Equiv W x • xi W := by
  apply (h1Equiv W).injective
  rw [map_smul, h1Equiv_xi, smul_eq_mul, mul_one]

/-- Base change of a functional on `H¹`. -/
def dualBC (φ : Module.Dual k (H1 W)) : Module.Dual k' (H1 (W.baseChange k')) :=
  algebraMap k k' (φ (xi W)) • xiDual (W.baseChange k')

/-- `dualBC φ` restricts to `φ` along the base-change map of Čech complexes. -/
theorem dualBC_spec (φ : Module.Dual k (H1 W)) (x : H1 W) :
    dualBC W φ (h1BC (algebraMap k k') W x) = algebraMap k k' (φ x) := by
  conv_lhs => rw [eq_smul_xi W x]
  conv_rhs => rw [eq_smul_xi W x]
  rw [LinearMap.map_smulₛₗ, h1BC_xi, dualBC, LinearMap.smul_apply, map_smul, xiDual,
    LinearEquiv.coe_coe, h1Equiv_xi, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one,
    map_mul, mul_comm]

/-- ... and it is the only `k'`-linear functional with this property. -/
theorem dualBC_unique (φ : Module.Dual k (H1 W)) (ψ : Module.Dual k' (H1 (W.baseChange k')))
    (hψ : ∀ x, ψ (h1BC (algebraMap k k') W x) = algebraMap k k' (φ x)) : ψ = dualBC W φ := by
  refine LinearMap.ext fun y => ?_
  rw [eq_smul_xi (W.baseChange k') y, map_smul, map_smul, ← h1BC_xi, hψ, dualBC_spec]

/-! ### `λ` -/

lemma eq_smul_ell (v : lambdaO W) : v = lambdaEquiv W v • ell W := by
  apply (lambdaEquiv W).injective
  rw [map_smul, lambdaEquiv_ell, smul_eq_mul, mul_one]

lemma one_tmul_smul (c : k) (v : lambdaO W) :
    (1 : k') ⊗ₜ[k] (c • v) = algebraMap k k' c • ((1 : k') ⊗ₜ[k] v) := by
  rw [TensorProduct.tmul_smul, algebraMap_smul]

/-- **The base-change isomorphism on `λ`.** -/
def lambdaBCIso : k' ⊗[k] lambdaO W ≃ₗ[k'] lambdaO (W.baseChange k') :=
  (Algebra.TensorProduct.basis k' (lambdaBasis W)).equiv (lambdaBasis (W.baseChange k'))
    (Equiv.refl Unit)

lemma lambdaBCIso_one_ell : lambdaBCIso (k' := k') W (1 ⊗ₜ ell W) = ell (W.baseChange k') := by
  have : (1 : k') ⊗ₜ[k] ell W = Algebra.TensorProduct.basis k' (lambdaBasis W) () := by
    rw [Algebra.TensorProduct.basis_apply, lambdaBasis_apply]
  rw [this, lambdaBCIso, Module.Basis.equiv_apply, lambdaBasis_apply]

lemma lambdaBCIso_one_tmul (v : lambdaO W) :
    lambdaBCIso (k' := k') W (1 ⊗ₜ v) =
      algebraMap k k' (lambdaEquiv W v) • ell (W.baseChange k') := by
  conv_lhs => rw [eq_smul_ell W v]
  rw [one_tmul_smul, map_smul, lambdaBCIso_one_ell]

/-- **`lambdaBCIso` is induced by the base-change maps on `H⁰` and `H¹`.** -/
theorem lambdaBCIso_tmul (h : H0 W) (φ : Module.Dual k (H1 W)) :
    lambdaBCIso (k' := k') W (1 ⊗ₜ (h ⊗ₜ φ)) = h0BC W h ⊗ₜ dualBC W φ := by
  rw [lambdaBCIso_one_tmul]
  have hφ : φ = φ (xi W) • xiDual W := by
    refine LinearMap.ext fun x => ?_
    conv_lhs => rw [eq_smul_xi W x]
    rw [map_smul, LinearMap.smul_apply, xiDual, LinearEquiv.coe_coe, smul_eq_mul, smul_eq_mul,
      mul_comm]
  have hv : h ⊗ₜ[k] φ = (h0Equiv W h * φ (xi W)) • ell W := by
    conv_lhs => rw [eq_smul_one0 W h, hφ]
    rw [ell, TensorProduct.smul_tmul_smul]
  rw [hv, map_smul, lambdaEquiv_ell, smul_eq_mul, mul_one]
  show _ = (algebraMap k k' (h0Equiv W h) • one0 (W.baseChange k')) ⊗ₜ[k']
    (algebraMap k k' (φ (xi W)) • xiDual (W.baseChange k'))
  rw [TensorProduct.smul_tmul_smul, map_mul, ell]

/-! ### `λ^{⊗12}` and the Mumford section -/

lemma lambdaPow12Basis_apply (p : Fin 12 → Unit) : lambdaPow12Basis W p = ellPow12 W := by
  rw [lambdaPow12Basis, Basis.piTensorProduct_apply, ellPow12]
  simp only [lambdaBasis_apply]

/-- **The base-change isomorphism on `λ^{⊗12}`.** -/
def lambdaPow12BCIso : k' ⊗[k] lambdaPow12 W ≃ₗ[k'] lambdaPow12 (W.baseChange k') :=
  (Algebra.TensorProduct.basis k' (lambdaPow12Basis W)).equiv
    (lambdaPow12Basis (W.baseChange k')) (Equiv.refl _)

lemma lambdaPow12BCIso_one_ellPow12 :
    lambdaPow12BCIso (k' := k') W (1 ⊗ₜ ellPow12 W) = ellPow12 (W.baseChange k') := by
  have : (1 : k') ⊗ₜ[k] ellPow12 W = Algebra.TensorProduct.basis k' (lambdaPow12Basis W) default := by
    rw [Algebra.TensorProduct.basis_apply, lambdaPow12Basis_apply]
  rw [this, lambdaPow12BCIso, Module.Basis.equiv_apply, lambdaPow12Basis_apply]

/-- **`lambdaPow12BCIso` is the twelfth tensor power of `lambdaBCIso`.** -/
theorem lambdaPow12BCIso_tprod (m : Fin 12 → lambdaO W) :
    lambdaPow12BCIso (k' := k') W (1 ⊗ₜ PiTensorProduct.tprod k m) =
      PiTensorProduct.tprod k' (fun i => lambdaBCIso (k' := k') W (1 ⊗ₜ m i)) := by
  have hm : m = fun i => lambdaEquiv W (m i) • ell W := funext fun i => eq_smul_ell W (m i)
  simp only [lambdaBCIso_one_tmul]
  conv_lhs => rw [hm]
  rw [MultilinearMap.map_smul_univ, TensorProduct.tmul_smul, ← algebraMap_smul k',
    map_smul, show (PiTensorProduct.tprod k fun _ => ell W) = ellPow12 W from rfl,
    lambdaPow12BCIso_one_ellPow12, MultilinearMap.map_smul_univ, map_prod]
  rfl

/-- **Base-change compatibility of the Mumford section.** -/
theorem lambdaPow12BCIso_mumfordSection :
    lambdaPow12BCIso (k' := k') W (1 ⊗ₜ mumfordSection W) = mumfordSection (W.baseChange k') := by
  rw [mumfordSection, TensorProduct.tmul_smul, ← algebraMap_smul k', map_smul,
    lambdaPow12BCIso_one_ellPow12, mumfordSection, WeierstrassCurve.map_Δ]

end ArithCoh.UniversalWeierstrass
