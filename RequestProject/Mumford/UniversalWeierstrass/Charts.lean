import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.RingTheory.AlgebraTower
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-!
# The standard two-chart cover of a Weierstrass cubic

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` and the committed receipt.

For a Weierstrass curve `W` over an arbitrary commutative ring `k`, the projective
cubic `E_W = V(Y²Z + a₁XYZ + a₃YZ² − X³ − a₂X²Z − a₄XZ² − a₆Z³) ⊂ ℙ²_k` is covered by
the two standard opens `D₊(Z)` and `D₊(Y)` (on `E_W`, `Y = Z = 0` forces `X³ = 0`).
Their coordinate rings and the ring of the overlap are, with `x = X/Z`, `y = Y/Z`,
`x' = X/Y`, `z = Z/Y`:

* `ZRing W = k[y][x] ⧸ (F)`, `F = x³ + a₂x² + (a₄ − a₁y)x + (a₆ − y² − a₃y)`;
* `YRing W = k[z][x'] ⧸ (G)`, `G = x'³ + a₂z x'² + (a₄z² − a₁z)x' + (a₆z³ − a₃z² − z)`;
* `OvRing W = k[y,y⁻¹][x] ⧸ (F)`, the ring of `D₊(Y) ∩ D₊(Z)`;

with restriction maps `x ↦ x, y ↦ y` and `x' ↦ x/y, z ↦ 1/y`.

`F = −W(x,y,1)` and `G = −W(x',1,z)`; both are monic cubics in the `X`-coordinate over
the polynomial ring in the other coordinate, for EVERY coefficient ring `k` (no
smoothness, no inverted primes; singular fibres included). Hence each ring is free over
`k`, with the explicit bases constructed below, and each restriction map sends basis
vectors to basis vectors:

* `x^i y^n  ↦ x^i y^n`        (`n ≥ 0`),
* `x'^i z^n ↦ x^i y^(−n−i)`   (`n ≥ 0`).

Honest scope: the rings are the actual chart rings of the plane cubic, presented as
quotients of polynomial rings; the scheme `Proj` and Mathlib sheaf cohomology are not
used. That the overlap ring is the localisation of `ZRing W` at `y` is proved in
`UniversalWeierstrass/Cech.lean` (`ovRing_isLocalization`).
-/

open Polynomial
open LaurentPolynomial (T T_add T_zero)

noncomputable section

set_option linter.unusedSectionVars false

namespace ArithCoh.UniversalWeierstrass

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-- The affine (`Z ≠ 0`) Weierstrass equation, as a monic cubic in `x` over `k[y]`. -/
def zPoly : (k[X])[X] :=
  X ^ 3 + C (C W.a₂) * X ^ 2 + C (C W.a₄ - C W.a₁ * X) * X +
    C (C W.a₆ - X ^ 2 - C W.a₃ * X)

/-- The infinity-chart (`Y ≠ 0`) equation, as a monic cubic in `x'` over `k[z]`. -/
def yPoly : (k[X])[X] :=
  X ^ 3 + C (C W.a₂ * X) * X ^ 2 + C (C W.a₄ * X ^ 2 - C W.a₁ * X) * X +
    C (C W.a₆ * X ^ 3 - C W.a₃ * X ^ 2 - X)

/-- The overlap equation over the Laurent ring `k[y,y⁻¹]`. -/
def ovPoly : (LaurentPolynomial k)[X] := (zPoly W).map Polynomial.toLaurent

lemma zPoly_monic : (zPoly W).Monic := by
  unfold zPoly; monicity!

lemma yPoly_monic : (yPoly W).Monic := by
  unfold yPoly; monicity!

lemma ovPoly_monic : (ovPoly W).Monic := (zPoly_monic W).map _

lemma zPoly_natDegree : (zPoly W).natDegree = 3 := by
  unfold zPoly; compute_degree!

lemma yPoly_natDegree : (yPoly W).natDegree = 3 := by
  unfold yPoly; compute_degree!

lemma ovPoly_natDegree : (ovPoly W).natDegree = 3 := by
  rw [ovPoly, (zPoly_monic W).natDegree_map, zPoly_natDegree]

/-- Coordinate ring of the affine chart `D₊(Z)`. -/
abbrev ZRing := AdjoinRoot (zPoly W)
/-- Coordinate ring of the chart at infinity `D₊(Y)`. -/
abbrev YRing := AdjoinRoot (yPoly W)
/-- Coordinate ring of the overlap `D₊(Y) ∩ D₊(Z)`. -/
abbrev OvRing := AdjoinRoot (ovPoly W)

/-- `y ^ n` (`n ∈ ℤ`) in the overlap ring. -/
def ovY (n : ℤ) : OvRing W := AdjoinRoot.of (ovPoly W) (T n)

lemma ovY_add (m n : ℤ) : ovY W (m + n) = ovY W m * ovY W n := by
  simp only [ovY, T_add, map_mul]

lemma ovY_zero : ovY W 0 = 1 := by simp only [ovY, T_zero, map_one]

lemma ovY_mul_neg (n : ℤ) : ovY W n * ovY W (-n) = 1 := by
  rw [← ovY_add, add_neg_cancel, ovY_zero]

lemma ov_of_C (c : k) :
    AdjoinRoot.of (ovPoly W) (LaurentPolynomial.C c) = algebraMap k (OvRing W) c := rfl

/-! ### Restriction maps -/

/-- Base map `k[y] → OvRing`. -/
def zBase : k[X] →+* OvRing W := (AdjoinRoot.of (ovPoly W)).comp Polynomial.toLaurent

/-- Base map `k[z] → OvRing`, `z ↦ y⁻¹`. -/
def yBase : k[X] →+* OvRing W :=
  Polynomial.eval₂RingHom (algebraMap k (OvRing W)) (ovY W (-1))

lemma zBase_C (c : k) : zBase W (C c) = algebraMap k (OvRing W) c := by
  rw [zBase, RingHom.comp_apply, Polynomial.toLaurent_C, ov_of_C]

lemma zBase_X : zBase W X = ovY W 1 := by
  rw [zBase, RingHom.comp_apply, Polynomial.toLaurent_X]; rfl

lemma zBase_X_pow (n : ℕ) : zBase W (X ^ n) = ovY W n := by
  rw [zBase, RingHom.comp_apply, Polynomial.toLaurent_X_pow]; rfl

lemma zPoly_eval₂_root :
    (zPoly W).eval₂ (zBase W) (AdjoinRoot.root (ovPoly W)) = 0 := by
  rw [zBase, ← Polynomial.eval₂_map, ← ovPoly, AdjoinRoot.eval₂_root]

/-- The relation satisfied by `x` in the overlap ring, written out. -/
lemma ov_relation :
    AdjoinRoot.root (ovPoly W) ^ 3 + algebraMap k _ W.a₂ * AdjoinRoot.root (ovPoly W) ^ 2 +
      (algebraMap k _ W.a₄ - algebraMap k _ W.a₁ * ovY W 1) * AdjoinRoot.root (ovPoly W) +
      (algebraMap k _ W.a₆ - ovY W 1 ^ 2 - algebraMap k _ W.a₃ * ovY W 1) = 0 := by
  have h := zPoly_eval₂_root W
  simp only [zPoly, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C] at h
  simp only [map_sub, map_mul, map_pow, zBase_C, zBase_X] at h
  exact h

lemma yPoly_eval₂_root :
    (yPoly W).eval₂ (yBase W) (AdjoinRoot.root (ovPoly W) * ovY W (-1)) = 0 := by
  have hr := ov_relation W
  have hst : ovY W 1 * ovY W (-1) = 1 := ovY_mul_neg W 1
  simp only [yPoly, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
  simp only [yBase, coe_eval₂RingHom, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X,
    eval₂_C]
  set r := AdjoinRoot.root (ovPoly W)
  set s := ovY W (-1)
  set t := ovY W 1
  linear_combination s ^ 3 * hr +
    (algebraMap k _ W.a₁ * r * s ^ 2 + algebraMap k _ W.a₃ * s ^ 2 + s * (t * s + 1)) * hst

/-- Restriction `O(D₊(Z)) → O(D₊(Y) ∩ D₊(Z))`. -/
def resZ : ZRing W →ₐ[k] OvRing W :=
  { AdjoinRoot.lift (zBase W) (AdjoinRoot.root (ovPoly W)) (zPoly_eval₂_root W) with
    commutes' := fun c => by
      change AdjoinRoot.lift _ _ _ (algebraMap k (ZRing W) c) = _
      rw [show algebraMap k (ZRing W) c = AdjoinRoot.of _ (C c) from rfl, AdjoinRoot.lift_of,
        zBase_C] }

/-- Restriction `O(D₊(Y)) → O(D₊(Y) ∩ D₊(Z))`, `x' ↦ x/y`, `z ↦ 1/y`. -/
def resY : YRing W →ₐ[k] OvRing W :=
  { AdjoinRoot.lift (yBase W) (AdjoinRoot.root (ovPoly W) * ovY W (-1))
      (yPoly_eval₂_root W) with
    commutes' := fun c => by
      change AdjoinRoot.lift _ _ _ (algebraMap k (YRing W) c) = _
      rw [show algebraMap k (YRing W) c = AdjoinRoot.of _ (C c) from rfl, AdjoinRoot.lift_of,
        yBase, coe_eval₂RingHom, eval₂_C] }

lemma resZ_of (p : k[X]) : resZ W (AdjoinRoot.of _ p) = zBase W p :=
  AdjoinRoot.lift_of (h := zPoly_eval₂_root W)

lemma resZ_root : resZ W (AdjoinRoot.root _) = AdjoinRoot.root (ovPoly W) :=
  AdjoinRoot.lift_root (h := zPoly_eval₂_root W)

lemma resY_of (p : k[X]) : resY W (AdjoinRoot.of _ p) = yBase W p :=
  AdjoinRoot.lift_of (h := yPoly_eval₂_root W)

lemma resY_root : resY W (AdjoinRoot.root _) = AdjoinRoot.root (ovPoly W) * ovY W (-1) :=
  AdjoinRoot.lift_root (h := yPoly_eval₂_root W)

/-! ### Bases -/

/-- `k`-basis `x^i y^n` of `ZRing W`, indexed by `(n, i) ∈ ℕ × Fin 3`. -/
def zBasis : Module.Basis (ℕ × Fin 3) k (ZRing W) :=
  (Polynomial.basisMonomials k).smulTower
    ((AdjoinRoot.powerBasis' (zPoly_monic W)).basis.reindex (finCongr (zPoly_natDegree W)))

/-- `k`-basis `x'^i z^n` of `YRing W`, indexed by `(n, i) ∈ ℕ × Fin 3`. -/
def yBasis : Module.Basis (ℕ × Fin 3) k (YRing W) :=
  (Polynomial.basisMonomials k).smulTower
    ((AdjoinRoot.powerBasis' (yPoly_monic W)).basis.reindex (finCongr (yPoly_natDegree W)))

/-- `k`-basis `x^i y^m` of `OvRing W`, indexed by `(m, i) ∈ ℤ × Fin 3`. -/
def ovBasis : Module.Basis (ℤ × Fin 3) k (OvRing W) :=
  (AddMonoidAlgebra.basis ℤ k).smulTower
    ((AdjoinRoot.powerBasis' (ovPoly_monic W)).basis.reindex (finCongr (ovPoly_natDegree W)))

lemma zBasis_apply (n : ℕ) (i : Fin 3) :
    zBasis W (n, i) = AdjoinRoot.of _ (X ^ n) * AdjoinRoot.root (zPoly W) ^ (i : ℕ) := by
  simp only [zBasis, Module.Basis.smulTower_apply, Module.Basis.reindex_apply,
    PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen, Polynomial.coe_basisMonomials,
    Polynomial.monomial_one_right_eq_X_pow, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
  rfl

lemma yBasis_apply (n : ℕ) (i : Fin 3) :
    yBasis W (n, i) = AdjoinRoot.of _ (X ^ n) * AdjoinRoot.root (yPoly W) ^ (i : ℕ) := by
  simp only [yBasis, Module.Basis.smulTower_apply, Module.Basis.reindex_apply,
    PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen, Polynomial.coe_basisMonomials,
    Polynomial.monomial_one_right_eq_X_pow, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
  rfl

lemma ovBasis_apply (m : ℤ) (i : Fin 3) :
    ovBasis W (m, i) = ovY W m * AdjoinRoot.root (ovPoly W) ^ (i : ℕ) := by
  rw [ovBasis, Module.Basis.smulTower_apply, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
    AdjoinRoot.powerBasis'_gen, AddMonoidAlgebra.basis_apply, Algebra.smul_def,
    AdjoinRoot.algebraMap_eq]
  rfl

lemma ovY_pow (m : ℤ) (j : ℕ) : ovY W m ^ j = ovY W (j * m) := by
  rw [ovY, ← map_pow, LaurentPolynomial.T_pow]; rfl

/-- The restriction from the affine chart sends `x^i y^n ↦ x^i y^n`. -/
lemma resZ_basis (n : ℕ) (i : Fin 3) :
    resZ W (zBasis W (n, i)) = ovBasis W ((n : ℤ), i) := by
  simp only [zBasis_apply, ovBasis_apply, map_mul, map_pow, resZ_of, resZ_root, zBase_X, ovY_pow,
    mul_one]

/-- The restriction from the chart at infinity sends `x'^i z^n ↦ x^i y^(-n-i)`. -/
lemma resY_basis (n : ℕ) (i : Fin 3) :
    resY W (yBasis W (n, i)) = ovBasis W (-(n : ℤ) - i, i) := by
  simp only [yBasis_apply, ovBasis_apply, map_mul, map_pow, resY_of, resY_root, yBase,
    coe_eval₂RingHom, eval₂_X, mul_pow, ovY_pow]
  rw [show -(n : ℤ) - (i : ℕ) = n * -1 + (i : ℕ) * -1 by ring, ovY_add]
  ring

end ArithCoh.UniversalWeierstrass
