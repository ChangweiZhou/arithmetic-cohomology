import RequestProject.Deligne.MonogenicAlg
import RequestProject.Deligne.P1Cover

/-!
# Monogenic covers of `ℙ¹_R` as `P1Cover`s (worker D, MG1)

Over **any** commutative ring `R`. `MonoData R` is:
* `F₀ ∈ R[x][r₀]` monic of degree `n + 1` (chart `U₀ = Spec R[x]`),
* `F₁ ∈ R[y][r₁]` monic of degree `n + 1` (chart `U∞ = Spec R[y]`),
* the gluing `y = x⁻¹`, `r₁ = x^{-m} r₀`, i.e. `F₀(x, xᵐ r₁) = 0` in `A₀₁ = R[y^±][r₁]/(F₁)`
  (`hrel`).

`MonoData.cover : P1Cover R` has `A₀ = R[x][r₀]/(F₀)`, `A₁ = R[y][r₁]/(F₁)`, `A₀₁` as above,
coordinates in the power bases `1, r, …, rⁿ` (`e0`, `e1`) and, on the overlap, in the frame
`ρ₀(r₀ⁱ) = y^{-mi} r₁ⁱ` written in `x` (`e01`). The transition matrix of `π_*𝒪` is
**`gM = diag(x^{-mi})`**, read off from `r₁ = x^{-m} r₀`: no matrix is supplied as input.

The conventions match `UniversalWeierstrass` (`ZRing`, `YRing`, `OvRing`, `resZ`, `resY`): `ρ₁` is
literally `lift (of ∘ toLaurent) root`, and `ρ₀` is `lift (eval₂ … y⁻¹) (root · y^{-m})`.

Mirrors Codex's `P1Cover.ofFieldWithBases` (`FieldCover.lean`, fields only) with explicit
power bases over a general base. **General.**
-/

noncomputable section
open Polynomial LaurentPolynomial Matrix
universe u

namespace ArithCoh.Deligne.Mgc

variable {R : Type u} [CommRing R]

/-- The overlap equation `F₁` over `R[y^±]`. -/
def ovP (F1 : R[X][X]) : (LaurentPolynomial R)[X] := F1.map Polynomial.toLaurent

variable (R)

/-- **A monogenic cover of `ℙ¹_R`**: `F₀` monic of degree `n + 1` in `r₀` over `R[x]`, `F₁` monic
of degree `n + 1` in `r₁` over `R[y]`, glued over `y = x⁻¹` by `r₁ = x^{-m} r₀`. The overlap is
`R[y^±][r₁]/(F₁)`; `hrel` says `F₀(x, xᵐ r₁) = 0` there. -/
structure MonoData where
  n : ℕ
  m : ℕ
  F0 : R[X][X]
  F1 : R[X][X]
  hF0 : F0.Monic
  hF1 : F1.Monic
  hd0 : F0.natDegree = n + 1
  hd1 : F1.natDegree = n + 1
  hrel : F0.eval₂ (eval₂RingHom (algebraMap R (AdjoinRoot (ovP F1)))
      (AdjoinRoot.of (ovP F1) (T (-1))))
      (AdjoinRoot.root (ovP F1) * AdjoinRoot.of (ovP F1) (T (-(m : ℤ)))) = 0

variable {R} (D : MonoData R)

namespace MonoData

/-- The overlap ring `R[y^±][r₁]/(F₁)`. -/
abbrev A01 : Type u := AdjoinRoot (ovP D.F1)

theorem hF01 : (ovP D.F1).Monic := D.hF1.map _

theorem hd01 : (ovP D.F1).natDegree = D.n + 1 := by
  rw [ovP, Polynomial.natDegree_map_eq_of_injective Polynomial.toLaurent_injective, D.hd1]

/-- `R[x] → A₀₁`, `x ↦ y⁻¹`. -/
def base0 : R[X] →+* D.A01 :=
  eval₂RingHom (algebraMap R D.A01) (AdjoinRoot.of (ovP D.F1) (T (-1)))

theorem base0_eq (p : R[X]) :
    D.base0 p = AdjoinRoot.of (ovP D.F1) (invert (toLaurent p)) := by
  have : D.base0 = (AdjoinRoot.of (ovP D.F1)).comp
      ((invert : R[T;T⁻¹] ≃ₐ[R] R[T;T⁻¹]).toRingEquiv.toRingHom.comp toLaurent) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [base0]; rfl
    · simp [base0]
  rw [this]; rfl

/-- `R[y] → A₀₁`. -/
def base1 : R[X] →+* D.A01 := (AdjoinRoot.of (ovP D.F1)).comp Polynomial.toLaurent

theorem F1_eval₂_root : D.F1.eval₂ D.base1 (AdjoinRoot.root (ovP D.F1)) = 0 := by
  rw [base1, ← Polynomial.eval₂_map]; exact AdjoinRoot.eval₂_root _

/-- Restriction from the chart over `y`: `r₁ ↦ r₁`. -/
def rho1 : AdjoinRoot D.F1 →ₐ[R] D.A01 :=
  { AdjoinRoot.lift D.base1 (AdjoinRoot.root (ovP D.F1)) D.F1_eval₂_root with
    commutes' := fun c => by
      change AdjoinRoot.lift _ _ _ (algebraMap R (AdjoinRoot D.F1) c) = _
      rw [show algebraMap R (AdjoinRoot D.F1) c = AdjoinRoot.of _ (Polynomial.C c) from rfl,
        AdjoinRoot.lift_of, base1, RingHom.comp_apply, Polynomial.toLaurent_C]
      rfl }

/-- Restriction from the chart over `x`: `x ↦ y⁻¹`, `r₀ ↦ y^{-m} r₁`. -/
def rho0 : AdjoinRoot D.F0 →ₐ[R] D.A01 :=
  { AdjoinRoot.lift D.base0
      (AdjoinRoot.root (ovP D.F1) * AdjoinRoot.of (ovP D.F1) (T (-(D.m : ℤ))))
      D.hrel with
    commutes' := fun c => by
      change AdjoinRoot.lift _ _ _ (algebraMap R (AdjoinRoot D.F0) c) = _
      rw [show algebraMap R (AdjoinRoot D.F0) c = AdjoinRoot.of _ (Polynomial.C c) from rfl,
        AdjoinRoot.lift_of, base0, coe_eval₂RingHom, Polynomial.eval₂_C] }

theorem rho0_of (p : R[X]) : D.rho0 (AdjoinRoot.of _ p) = D.base0 p := AdjoinRoot.lift_of D.hrel

theorem rho0_root : D.rho0 (AdjoinRoot.root _) =
    AdjoinRoot.root (ovP D.F1) * AdjoinRoot.of (ovP D.F1) (T (-(D.m : ℤ))) :=
  AdjoinRoot.lift_root D.hrel

theorem rho1_of (p : R[X]) :
    D.rho1 (AdjoinRoot.of _ p) = AdjoinRoot.of (ovP D.F1) (toLaurent p) :=
  AdjoinRoot.lift_of D.F1_eval₂_root

theorem rho1_root : D.rho1 (AdjoinRoot.root _) = AdjoinRoot.root (ovP D.F1) :=
  AdjoinRoot.lift_root D.F1_eval₂_root


/-- `p ↦ invert (yᵏ p)`: a `y`-Laurent coordinate rewritten in `x = y⁻¹`, twisted by `yᵏ`. -/
def tw (k : ℤ) : R[T;T⁻¹] ≃ₗ[R] R[T;T⁻¹] where
  toFun p := invert (T k * p)
  invFun p := T (-k) * invert p
  map_add' p q := by rw [mul_add, map_add]
  map_smul' c p := by rw [mul_smul_comm, map_smul]; rfl
  left_inv p := by
    simp only [map_mul, invert_T]
    rw [involutive_invert p, ← mul_assoc, ← T_add, neg_neg, neg_add_cancel, T_zero, one_mul]
  right_inv p := by
    simp only [map_mul, invert_T, neg_neg]
    rw [involutive_invert p, ← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul]

theorem tw_apply (k : ℤ) (p : R[T;T⁻¹]) : tw k p = invert (T k * p) := rfl

/-- The chart coordinates `A₀ ≃ R[x]^{n+1}` in the power basis of `r₀`. -/
def e0 : AdjoinRoot D.F0 ≃ₗ[R] (Fin (D.n + 1) → R[X]) :=
  (pb D.hF0 D.hd0).equivFun.restrictScalars R

/-- The chart coordinates `A₁ ≃ R[y]^{n+1}` in the power basis of `r₁`. -/
def e1 : AdjoinRoot D.F1 ≃ₗ[R] (Fin (D.n + 1) → R[X]) :=
  (pb D.hF1 D.hd1).equivFun.restrictScalars R

/-- The overlap coordinates in the frame `ρ₀(r₀ⁱ) = y^{-mi} r₁ⁱ`, written in `x = y⁻¹`. -/
def e01 : D.A01 ≃ₗ[R] Lam R (D.n + 1) :=
  ((pb D.hF01 D.hd01).equivFun.restrictScalars R).trans
    (LinearEquiv.piCongrRight fun i => tw ((D.m : ℤ) * (i : ℕ)))

theorem e01_apply (z : D.A01) (i : Fin (D.n + 1)) :
    D.e01 z i = invert (T ((D.m : ℤ) * (i : ℕ)) * (pb D.hF01 D.hd01).repr z i) := rfl

/-- The transition matrix of `π_*𝒪`: `diag(x^{-mi})`. -/
def gM : Matrix (Fin (D.n + 1)) (Fin (D.n + 1)) R[T;T⁻¹] :=
  diagonal fun i => T (-((D.m : ℤ) * (i : ℕ)))

/-- Its inverse `diag(x^{mi})`. -/
def gM' : Matrix (Fin (D.n + 1)) (Fin (D.n + 1)) R[T;T⁻¹] :=
  diagonal fun i => T ((D.m : ℤ) * (i : ℕ))

theorem repr_rho0 (a : AdjoinRoot D.F0) (i : Fin (D.n + 1)) :
    (pb D.hF01 D.hd01).repr (D.rho0 a) i =
      T (-(D.m : ℤ)) ^ (i : ℕ) * invert (toLaurent ((pb D.hF0 D.hd0).repr a i)) :=
  pb_repr_map D.hF0 D.hd0 D.hF01 D.hd01 D.rho0.toRingHom
    ((invert : R[T;T⁻¹] ≃ₐ[R] R[T;T⁻¹]).toRingEquiv.toRingHom.comp toLaurent) _
    (fun b => by change D.rho0 _ = _; rw [rho0_of, base0_eq]; rfl) D.rho0_root a i

theorem repr_rho1 (c : AdjoinRoot D.F1) (i : Fin (D.n + 1)) :
    (pb D.hF01 D.hd01).repr (D.rho1 c) i = toLaurent ((pb D.hF1 D.hd1).repr c i) := by
  have := pb_repr_map D.hF1 D.hd1 D.hF01 D.hd01 D.rho1.toRingHom toLaurent 1
    (fun b => D.rho1_of b) (by change D.rho1 _ = _; rw [rho1_root, map_one, mul_one]) c i
  exact this.trans (by rw [one_pow, one_mul])


/-- **The monogenic cover as a `P1Cover`** over any commutative ring `R`. -/
def cover : P1Cover R where
  A0 := AdjoinRoot D.F0
  A1 := AdjoinRoot D.F1
  A01 := D.A01
  ρ0 := D.rho0
  ρ1 := D.rho1
  x0 := AdjoinRoot.of _ X
  y1 := AdjoinRoot.of _ X
  hxy := by
    rw [rho0_of, rho1_of, base0_eq, ← map_mul, toLaurent_X, invert_T, ← T_add, neg_add_cancel,
      T_zero, map_one]
  d := D.n + 1
  e0 := D.e0
  e1 := D.e1
  e01 := D.e01
  he0 a := by
    change (pb D.hF0 D.hd0).equivFun (AdjoinRoot.of _ X * a) = X • (pb D.hF0 D.hd0).equivFun a
    rw [← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, map_smul]
  he1 a := by
    change (pb D.hF1 D.hd1).equivFun (AdjoinRoot.of _ X * a) = X • (pb D.hF1 D.hd1).equivFun a
    rw [← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, map_smul]
  he01 c := by
    funext i
    rw [rho0_of, base0_eq, ← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, Pi.smul_apply, e01_apply,
      e01_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, toLaurent_X]
    simp only [map_mul, invert_T, neg_neg]
    ring
  g := D.gM
  g' := D.gM'
  hgg := by
    rw [gM, gM', diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; rw [← T_add, neg_add_cancel, T_zero]
  hg'g := by
    rw [gM, gM', diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; rw [← T_add, add_neg_cancel, T_zero]
  hr0 a := by
    funext i
    rw [e01_apply, repr_rho0, iA_apply, T_pow, ← mul_assoc, ← T_add,
      show (D.m : ℤ) * (i : ℕ) + (i : ℕ) * -(D.m : ℤ) = 0 by ring, T_zero, one_mul,
      involutive_invert]
    rfl
  hr1 c := by
    funext i
    rw [e01_apply, repr_rho1, rB_apply, gM, mulVec_diagonal, iI_apply, map_mul, invert_T]
    rfl

end MonoData

end ArithCoh.Deligne.Mgc
