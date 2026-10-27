import RequestProject.Mumford.UniversalWeierstrass.Glue
import RequestProject.Mumford.UniversalWeierstrass.Lambda

/-!
# Shears `y ↦ y + s x + t`: Čech cover independence and invariance of the Mumford section

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` and the committed receipt.

Let `W'' = (1, 0, s, t) • W` (Mathlib variable change: old `y` = new `y` + `s x` + `t`).
The isomorphism `E_W → E_{W''}` fixes `D₊(Z)`. It does NOT preserve `D₊(Y)`: the standard
cover of `E_{W''}` corresponds on `E_W` to `{D₊(Z), D₊(Y'')}` with `Y'' = Y − sX − tZ`. So the
two Čech models of `H¹` use DIFFERENT covers, and we compare them through the refinement
`D₊(Z) ∩ D₊(Y) ∩ D₊(Y'')`.

In the chart `B = O(D₊Y)` of `W`, with coordinates `x' = x/y`, `z = 1/y`:
* `D₊(Y) ∩ D₊(Y'') = D(g)`, where `g = Y''/Y = 1 − s x' − t z`;
* `D(z) ∪ D(g) = Spec B` (`isCoprime_z_g`, using `x'³ = z q`);
* `T = B[1/(z g)]` is the ring of the triple intersection, and `Bg = B[1/g]` that of
  `D₊(Y) ∩ D₊(Y'')`.

We construct the actual ring maps `jz : O(D₊Z ∩ D₊Y) → T`, `jpp : O(D₊Z ∩ D₊Y'') → T`, and
`jg : Bg → T`, and the coordinate isomorphism `psi` of the common affine chart. We prove the
compatibilities, so `D₊(Z)`-regular and `D₊(Y'')`-regular functions land in `D₊(Z)`- and
`Bg`-regular functions. Using the sheaf property `glue_two` of `Spec B` for `{D(z), D(g)}`:

* `coeffXi_eq_of_rel`: if `v`, `v''` define the same class on the refinement, then they have
  the same `x²y⁻¹`-coordinate;
* `exists_rel`: every class has such a partner.

Hence the induced comparison `h1Shear : H¹(W) ≅ H¹(W'')` is characterised by compatibility
with the refinement (`h1Shear_mk_of_rel`), and `xi ↦ xi`. Since `Δ` is shear invariant, the
Mumford section is invariant (`mumfordSection_shear`).
-/

open Polynomial
open LaurentPolynomial (T T_add T_zero)

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace ArithCoh.UniversalWeierstrass

variable {k : Type*} [CommRing k] [Nontrivial k]

/-- The variable change `(u, r, s, t) = (1, 0, s, t)`. -/
def shearChange (s t : k) : WeierstrassCurve.VariableChange k := ⟨1, 0, s, t⟩

/-- The sheared Weierstrass curve (old `y` = new `y` + `s x` + `t`). -/
def shearCurve (s t : k) (W : WeierstrassCurve k) : WeierstrassCurve k := shearChange s t • W

variable (W : WeierstrassCurve k) (s t : k)

lemma shear_a₁ : (shearCurve s t W).a₁ = W.a₁ + 2 * s := by
  simp [shearCurve, shearChange, WeierstrassCurve.variableChange_a₁]
lemma shear_a₂ : (shearCurve s t W).a₂ = W.a₂ - s * W.a₁ - s ^ 2 := by
  simp [shearCurve, shearChange, WeierstrassCurve.variableChange_a₂]
lemma shear_a₃ : (shearCurve s t W).a₃ = W.a₃ + 2 * t := by
  simp [shearCurve, shearChange, WeierstrassCurve.variableChange_a₃]
lemma shear_a₄ : (shearCurve s t W).a₄ = W.a₄ - s * W.a₃ - t * W.a₁ - 2 * s * t := by
  simp [shearCurve, shearChange, WeierstrassCurve.variableChange_a₄]
lemma shear_a₆ : (shearCurve s t W).a₆ = W.a₆ - t * W.a₃ - t ^ 2 := by
  simp [shearCurve, shearChange, WeierstrassCurve.variableChange_a₆]

lemma shear_Δ : (shearCurve s t W).Δ = W.Δ := by
  rw [shearCurve, WeierstrassCurve.variableChange_Δ]
  simp [shearChange]

/-! ### The chart at infinity `B = YRing W` -/

/-- `z = Z/Y` in `B`. -/
abbrev bz : YRing W := AdjoinRoot.of _ X
/-- `x' = X/Y` in `B`. -/
abbrev bx : YRing W := AdjoinRoot.root _

lemma y_of_C (c : k) : AdjoinRoot.of (yPoly W) (C c) = algebraMap k (YRing W) c := rfl

lemma y_relation :
    bx W ^ 3 + algebraMap k _ W.a₂ * bz W * bx W ^ 2 +
      (algebraMap k _ W.a₄ * bz W ^ 2 - algebraMap k _ W.a₁ * bz W) * bx W +
      (algebraMap k _ W.a₆ * bz W ^ 3 - algebraMap k _ W.a₃ * bz W ^ 2 - bz W) = 0 := by
  have h : Polynomial.eval₂ (AdjoinRoot.of (yPoly W)) (AdjoinRoot.root (yPoly W))
      (X ^ 3 + C (C W.a₂ * X) * X ^ 2 + C (C W.a₄ * X ^ 2 - C W.a₁ * X) * X +
        C (C W.a₆ * X ^ 3 - C W.a₃ * X ^ 2 - X)) = 0 := AdjoinRoot.eval₂_root (yPoly W)
  simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C] at h
  simp only [map_sub, map_mul, map_pow, y_of_C] at h
  linear_combination h

/-- `q` with `x'³ = z q`. -/
def bq : YRing W :=
  1 + algebraMap k _ W.a₁ * bx W + algebraMap k _ W.a₃ * bz W - algebraMap k _ W.a₂ * bx W ^ 2 -
    algebraMap k _ W.a₄ * bz W * bx W - algebraMap k _ W.a₆ * bz W ^ 2

lemma bx_cube : bx W ^ 3 = bz W * bq W := by
  rw [bq]; linear_combination y_relation W

/-- `g = Y''/Y = 1 − s x' − t z`. -/
def bg : YRing W := 1 - algebraMap k _ s * bx W - algebraMap k _ t * bz W

/-- `D(z) ∪ D(g) = Spec B`. -/
lemma isCoprime_z_g : IsCoprime (bz W) (bg W s t) := by
  refine ⟨algebraMap k _ s ^ 3 * bq W + algebraMap k _ t *
      (1 + algebraMap k _ s * bx W + algebraMap k _ s ^ 2 * bx W ^ 2),
    1 + algebraMap k _ s * bx W + algebraMap k _ s ^ 2 * bx W ^ 2, ?_⟩
  rw [bg, bq]
  linear_combination (-(algebraMap k (YRing W) s) ^ 3) * y_relation W

/-! ### The overlap ring is `B[1/z]` -/

lemma resY_bz : resY W (bz W) = ovY W (-1) := by
  rw [resY_of, yBase, coe_eval₂RingHom, eval₂_X]

lemma resY_bx : resY W (bx W) = AdjoinRoot.root (ovPoly W) * ovY W (-1) := resY_root W

lemma resY_bz_unit : IsUnit (resY W (bz W)) := by
  rw [resY_bz]; exact IsUnit.of_mul_eq_one (ovY W 1) (by rw [mul_comm, ovY_mul_neg])

lemma ov_surj_resY (v : OvRing W) : ∃ (n : ℕ) (b : YRing W), v * resY W (bz W) ^ n = resY W b := by
  have hv : v ∈ Submodule.span k (Set.range (ovBasis W)) := by
    rw [(ovBasis W).span_eq]; trivial
  simp_rw [resY_bz, ovY_pow]
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨m, i⟩, rfl⟩ := hx
    refine ⟨m.natAbs + 2, yBasis W ((((m.natAbs + 2 : ℕ) : ℤ) - m - (i : ℕ)).toNat, i), ?_⟩
    have hi : (i : ℕ) < 3 := i.isLt
    rw [resY_basis, ovBasis_apply, ovBasis_apply, Int.toNat_of_nonneg (by omega)]
    rw [mul_right_comm, ← ovY_add]
    congr 2; push_cast; ring
  | zero => exact ⟨0, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, b, hb⟩ := hx
    obtain ⟨m, c, hc⟩ := hy
    refine ⟨n + m, b * bz W ^ m + c * bz W ^ n, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, resY_bz, ovY_pow, ovY_pow, ← hb, ← hc,
      add_mul, Nat.cast_add, add_mul, ovY_add]
    ring
  | smul c x _ hx =>
    obtain ⟨n, b, hb⟩ := hx
    exact ⟨n, c • b, by rw [map_smul, ← hb, smul_mul_assoc]⟩

/-! ### The refinement rings -/

/-- `T = B[1/(z g)]`, the ring of `D₊(Z) ∩ D₊(Y) ∩ D₊(Y'')`. -/
abbrev TRing := Localization.Away (bz W * bg W s t)
/-- `Bg = B[1/g]`, the ring of `D₊(Y) ∩ D₊(Y'')`. -/
abbrev BgRing := Localization.Away (bg W s t)

/-- `B → T`. -/
abbrev iT : YRing W →+* TRing W s t := algebraMap _ _
/-- `B → Bg`. -/
abbrev ig : YRing W →+* BgRing W s t := algebraMap _ _

lemma iT_zg_unit : IsUnit (iT W s t (bz W * bg W s t)) :=
  IsLocalization.Away.algebraMap_isUnit _

lemma iT_z_unit : IsUnit (iT W s t (bz W)) := by
  have := iT_zg_unit W s t; rw [map_mul] at this; exact isUnit_of_mul_isUnit_left this

lemma iT_g_unit : IsUnit (iT W s t (bg W s t)) := by
  have := iT_zg_unit W s t; rw [map_mul] at this; exact isUnit_of_mul_isUnit_right this

lemma ig_g_unit : IsUnit (ig W s t (bg W s t)) := IsLocalization.Away.algebraMap_isUnit _

/-- `Bg → T`. -/
def jg : BgRing W s t →+* TRing W s t := IsLocalization.Away.lift (bg W s t) (iT_g_unit W s t)

lemma jg_ig (b : YRing W) : jg W s t (ig W s t b) = iT W s t b :=
  IsLocalization.Away.lift_eq _ _ _

/-- `1/z` in `T`. -/
def zinv : (TRing W s t)ˣ := (iT_z_unit W s t).unit⁻¹

lemma iT_z_mul_zinv : iT W s t (bz W) * (zinv W s t : TRing W s t) = 1 := by
  rw [zinv, IsUnit.mul_val_inv]

/-- `1/g` in `T` (the image of `1/g ∈ Bg`). -/
def ginvT : TRing W s t := jg W s t ((ig_g_unit W s t).unit⁻¹ : (BgRing W s t)ˣ)

lemma iT_g_mul_ginvT : iT W s t (bg W s t) * ginvT W s t = 1 := by
  rw [ginvT, ← jg_ig, ← map_mul, IsUnit.mul_val_inv, map_one]

/-! ### `jz : O(D₊Z ∩ D₊Y) → T` -/

/-- Base map `k[y,y⁻¹] → T`, `y ↦ 1/z`. -/
def jzBase : LaurentPolynomial k →+* TRing W s t :=
  LaurentPolynomial.eval₂ ((iT W s t).comp (algebraMap k (YRing W))) (zinv W s t)

lemma jzBase_C (c : k) : jzBase W s t (LaurentPolynomial.C c) = iT W s t (algebraMap k _ c) := by
  rw [jzBase, LaurentPolynomial.eval₂_C, RingHom.comp_apply]

lemma jzBase_T1 : jzBase W s t (T 1) = zinv W s t := by
  rw [jzBase, LaurentPolynomial.eval₂_T, zpow_one]

lemma jzBase_Tneg1 : jzBase W s t (T (-1)) = iT W s t (bz W) := by
  rw [jzBase, LaurentPolynomial.eval₂_T, zpow_neg, zpow_one, zinv, inv_inv, IsUnit.unit_spec]

lemma iT_y_relation :
    iT W s t (bx W) ^ 3 + iT W s t (algebraMap k _ W.a₂) * iT W s t (bz W) * iT W s t (bx W) ^ 2 +
      (iT W s t (algebraMap k _ W.a₄) * iT W s t (bz W) ^ 2 -
        iT W s t (algebraMap k _ W.a₁) * iT W s t (bz W)) * iT W s t (bx W) +
      (iT W s t (algebraMap k _ W.a₆) * iT W s t (bz W) ^ 3 -
        iT W s t (algebraMap k _ W.a₃) * iT W s t (bz W) ^ 2 - iT W s t (bz W)) = 0 := by
  have := congrArg (iT W s t) (y_relation W)
  simpa only [map_add, map_sub, map_mul, map_pow, map_zero] using this

lemma jz_eval₂_root :
    (ovPoly W).eval₂ (jzBase W s t) (iT W s t (bx W) * (zinv W s t : TRing W s t)) = 0 := by
  have hm : ∀ x, (ovPoly W).eval₂ (jzBase W s t) x =
      (zPoly W).eval₂ ((jzBase W s t).comp Polynomial.toLaurent) x := fun x =>
    Polynomial.eval₂_map _ _ _
  have hT : (jzBase W s t).comp Polynomial.toLaurent X = zinv W s t := by
    rw [RingHom.comp_apply, Polynomial.toLaurent_X, jzBase_T1]
  have hC : ∀ c : k, (jzBase W s t).comp Polynomial.toLaurent (C c) =
      iT W s t (algebraMap k _ c) := by
    intro c; rw [RingHom.comp_apply, Polynomial.toLaurent_C, jzBase_C]
  rw [hm]
  simp only [zPoly, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
  simp only [map_sub, map_mul, map_pow, hT, hC]
  have hz := iT_z_mul_zinv W s t
  have hG := iT_y_relation W s t
  set X' := iT W s t (bx W)
  set Z := iT W s t (bz W)
  set zi : TRing W s t := (zinv W s t : TRing W s t)
  set A1 := iT W s t (algebraMap k _ W.a₁)
  set A2 := iT W s t (algebraMap k _ W.a₂)
  set A3 := iT W s t (algebraMap k _ W.a₃)
  set A4 := iT W s t (algebraMap k _ W.a₄)
  set A6 := iT W s t (algebraMap k _ W.a₆)
  linear_combination (-X' ^ 2 * zi ^ 2 * A2 - X' * Z * zi ^ 2 * A4 + X' * zi ^ 2 * A1 - X' * zi * A4 -
      Z ^ 2 * zi ^ 2 * A6 + Z * zi ^ 2 * A3 - Z * zi * A6 + zi ^ 2 + zi * A3 - A6) * hz +
    zi ^ 3 * hG

/-- `O(D₊Z ∩ D₊Y) → T`. -/
def jz : OvRing W →+* TRing W s t :=
  AdjoinRoot.lift (jzBase W s t) (iT W s t (bx W) * (zinv W s t : TRing W s t))
    (jz_eval₂_root W s t)

lemma jz_of (p : LaurentPolynomial k) : jz W s t (AdjoinRoot.of _ p) = jzBase W s t p :=
  AdjoinRoot.lift_of (h := jz_eval₂_root W s t)

lemma jz_root : jz W s t (AdjoinRoot.root _) = iT W s t (bx W) * (zinv W s t : TRing W s t) :=
  AdjoinRoot.lift_root (h := jz_eval₂_root W s t)

lemma jz_alg (c : k) : jz W s t (algebraMap k _ c) = iT W s t (algebraMap k _ c) := by
  rw [← ov_of_C, jz_of, jzBase_C]

lemma jz_ovY1 : jz W s t (ovY W 1) = zinv W s t := by rw [ovY, jz_of, jzBase_T1]

lemma jz_ovYneg1 : jz W s t (ovY W (-1)) = iT W s t (bz W) := by rw [ovY, jz_of, jzBase_Tneg1]

lemma jz_smul (c : k) (v : OvRing W) :
    jz W s t (c • v) = iT W s t (algebraMap k _ c) * jz W s t v := by
  rw [Algebra.smul_def, map_mul, jz_alg]

/-- `jz` restricts `B`-functions as `B → T` does. -/
lemma jz_comp_resY : (jz W s t).comp (resY W).toRingHom = iT W s t := by
  refine AdjoinRoot.ringHom_ext ?_ ?_
  · refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, resY_of, yBase,
        coe_eval₂RingHom, eval₂_C, jz_alg]
      rfl
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, resY_of, yBase,
        coe_eval₂RingHom, eval₂_X, jz_ovYneg1]
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, resY_root, map_mul,
      jz_root, jz_ovYneg1]
    rw [mul_assoc, mul_comm (zinv W s t : TRing W s t), iT_z_mul_zinv, mul_one]

lemma jz_resY (b : YRing W) : jz W s t (resY W b) = iT W s t b :=
  congrArg (· b) (jz_comp_resY W s t)

/-! ### The sheared curve: `jpp : O(D₊Z ∩ D₊Y'') → T`, `psi`, `beta` -/

/-- `y'' = y − s x − t` in the overlap ring of `W`. -/
def yppO : OvRing W :=
  ovY W 1 - algebraMap k _ s * AdjoinRoot.root (ovPoly W) - algebraMap k _ t

lemma yppO_eq : yppO W s t = resY W (bg W s t) * ovY W 1 := by
  rw [yppO, bg, map_sub, map_sub, map_one, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes,
    resY_bx, resY_bz]
  have h2 : ovY W (-1) * ovY W 1 = 1 := by rw [mul_comm]; exact ovY_mul_neg W 1
  linear_combination (algebraMap k (OvRing W) s * AdjoinRoot.root (ovPoly W) +
    algebraMap k (OvRing W) t) * h2

lemma jz_yppO : jz W s t (yppO W s t) = iT W s t (bg W s t) * (zinv W s t : TRing W s t) := by
  rw [yppO_eq, map_mul, jz_resY, jz_ovY1]

lemma jz_yppO_isUnit : IsUnit (jz W s t (yppO W s t)) := by
  rw [jz_yppO]; exact (iT_g_unit W s t).mul (zinv W s t).isUnit

/-- `y''` as a unit of `T`. -/
def yppUnit : (TRing W s t)ˣ := (jz_yppO_isUnit W s t).unit

lemma yppUnit_inv : ((yppUnit W s t)⁻¹ : (TRing W s t)ˣ).val = iT W s t (bz W) * ginvT W s t := by
  apply Units.inv_eq_of_mul_eq_one_right
  rw [yppUnit, IsUnit.unit_spec, jz_yppO]
  have h1 := iT_z_mul_zinv W s t
  have h2 := iT_g_mul_ginvT W s t
  linear_combination (iT W s t (bg W s t) * ginvT W s t) * h1 + h2

/-- Base map `k[y'',y''⁻¹] → T`. -/
def jppBase : LaurentPolynomial k →+* TRing W s t :=
  LaurentPolynomial.eval₂ ((iT W s t).comp (algebraMap k (YRing W))) (yppUnit W s t)

lemma jppBase_C (c : k) : jppBase W s t (LaurentPolynomial.C c) = iT W s t (algebraMap k _ c) := by
  rw [jppBase, LaurentPolynomial.eval₂_C, RingHom.comp_apply]

lemma jppBase_T1 : jppBase W s t (T 1) = jz W s t (yppO W s t) := by
  rw [jppBase, LaurentPolynomial.eval₂_T, zpow_one, yppUnit, IsUnit.unit_spec]

lemma jppBase_Tneg1 : jppBase W s t (T (-1)) = iT W s t (bz W) * ginvT W s t := by
  rw [jppBase, LaurentPolynomial.eval₂_T, zpow_neg, zpow_one, yppUnit_inv]

lemma jz_ov_relation :
    jz W s t (AdjoinRoot.root _) ^ 3 + iT W s t (algebraMap k _ W.a₂) * jz W s t (AdjoinRoot.root _) ^ 2 +
      (iT W s t (algebraMap k _ W.a₄) - iT W s t (algebraMap k _ W.a₁) * jz W s t (ovY W 1)) *
        jz W s t (AdjoinRoot.root _) +
      (iT W s t (algebraMap k _ W.a₆) - jz W s t (ovY W 1) ^ 2 -
        iT W s t (algebraMap k _ W.a₃) * jz W s t (ovY W 1)) = 0 := by
  have := congrArg (jz W s t) (ov_relation W)
  simpa only [map_add, map_sub, map_mul, map_pow, map_zero, jz_alg] using this

lemma jpp_eval₂_root :
    (ovPoly (shearCurve s t W)).eval₂ (jppBase W s t) (jz W s t (AdjoinRoot.root _)) = 0 := by
  have hm : ∀ x, (ovPoly (shearCurve s t W)).eval₂ (jppBase W s t) x =
      (zPoly (shearCurve s t W)).eval₂ ((jppBase W s t).comp Polynomial.toLaurent) x := fun x =>
    Polynomial.eval₂_map _ _ _
  have hT : (jppBase W s t).comp Polynomial.toLaurent X = jz W s t (yppO W s t) := by
    rw [RingHom.comp_apply, Polynomial.toLaurent_X, jppBase_T1]
  have hC : ∀ c : k, (jppBase W s t).comp Polynomial.toLaurent (C c) =
      iT W s t (algebraMap k _ c) := by
    intro c; rw [RingHom.comp_apply, Polynomial.toLaurent_C, jppBase_C]
  rw [hm]
  simp only [zPoly, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
  simp only [map_sub, map_mul, map_pow, hT, hC]
  rw [shear_a₁, shear_a₂, shear_a₃, shear_a₄, shear_a₆, yppO]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, jz_alg]
  linear_combination jz_ov_relation W s t

/-- `O(D₊Z ∩ D₊Y'') → T`: the overlap ring of the sheared curve maps to the triple
intersection. -/
def jpp : OvRing (shearCurve s t W) →+* TRing W s t :=
  AdjoinRoot.lift (jppBase W s t) (jz W s t (AdjoinRoot.root _)) (jpp_eval₂_root W s t)

lemma jpp_of (p : LaurentPolynomial k) : jpp W s t (AdjoinRoot.of _ p) = jppBase W s t p :=
  AdjoinRoot.lift_of (h := jpp_eval₂_root W s t)

lemma jpp_root : jpp W s t (AdjoinRoot.root _) = jz W s t (AdjoinRoot.root _) :=
  AdjoinRoot.lift_root (h := jpp_eval₂_root W s t)

lemma jpp_alg (c : k) : jpp W s t (algebraMap k _ c) = iT W s t (algebraMap k _ c) := by
  rw [← ov_of_C, jpp_of, jppBase_C]

lemma jpp_smul (c : k) (v : OvRing (shearCurve s t W)) :
    jpp W s t (c • v) = iT W s t (algebraMap k _ c) * jpp W s t v := by
  rw [Algebra.smul_def, map_mul, jpp_alg]

/-! #### The common affine chart -/

lemma z_of_C (c : k) : AdjoinRoot.of (zPoly W) (C c) = algebraMap k (ZRing W) c := rfl

lemma z_relation :
    AdjoinRoot.root (zPoly W) ^ 3 + algebraMap k _ W.a₂ * AdjoinRoot.root (zPoly W) ^ 2 +
      (algebraMap k _ W.a₄ - algebraMap k _ W.a₁ * AdjoinRoot.of (zPoly W) X) *
        AdjoinRoot.root (zPoly W) +
      (algebraMap k _ W.a₆ - AdjoinRoot.of (zPoly W) X ^ 2 -
        algebraMap k _ W.a₃ * AdjoinRoot.of (zPoly W) X) = 0 := by
  have h : Polynomial.eval₂ (AdjoinRoot.of (zPoly W)) (AdjoinRoot.root (zPoly W))
      (X ^ 3 + C (C W.a₂) * X ^ 2 + C (C W.a₄ - C W.a₁ * X) * X +
        C (C W.a₆ - X ^ 2 - C W.a₃ * X)) = 0 := AdjoinRoot.eval₂_root (zPoly W)
  simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C] at h
  simp only [map_sub, map_mul, map_pow, z_of_C] at h
  linear_combination h

/-- Base map of `psi`: `y'' ↦ y − s x − t`. -/
def psiBase : k[X] →+* ZRing W :=
  Polynomial.eval₂RingHom (algebraMap k (ZRing W))
    (AdjoinRoot.of _ X - algebraMap k _ s * AdjoinRoot.root _ - algebraMap k _ t)

lemma psi_eval₂_root :
    (zPoly (shearCurve s t W)).eval₂ (psiBase W s t) (AdjoinRoot.root (zPoly W)) = 0 := by
  show Polynomial.eval₂ (psiBase W s t) (AdjoinRoot.root (zPoly W))
    (X ^ 3 + C (C (shearCurve s t W).a₂) * X ^ 2 +
      C (C (shearCurve s t W).a₄ - C (shearCurve s t W).a₁ * X) * X +
      C (C (shearCurve s t W).a₆ - X ^ 2 - C (shearCurve s t W).a₃ * X)) = 0
  simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
  simp only [psiBase, coe_eval₂RingHom, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
  rw [shear_a₁, shear_a₂, shear_a₃, shear_a₄, shear_a₆]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
  linear_combination z_relation W

/-- The coordinate isomorphism of the common affine chart `D₊(Z)`, as a pullback of functions:
`x ↦ x`, `y'' ↦ y − s x − t`. -/
def psi : ZRing (shearCurve s t W) →+* ZRing W :=
  AdjoinRoot.lift (psiBase W s t) (AdjoinRoot.root _) (psi_eval₂_root W s t)

lemma psi_of (p : k[X]) : psi W s t (AdjoinRoot.of _ p) = psiBase W s t p :=
  AdjoinRoot.lift_of (h := psi_eval₂_root W s t)

lemma psi_root : psi W s t (AdjoinRoot.root _) = AdjoinRoot.root (zPoly W) :=
  AdjoinRoot.lift_root (h := psi_eval₂_root W s t)

lemma psi_alg (c : k) : psi W s t (algebraMap k _ c) = algebraMap k _ c := by
  rw [← z_of_C, psi_of, psiBase, coe_eval₂RingHom, eval₂_C]

/-- Compatibility on the common affine chart. -/
lemma jpp_resZ (α : ZRing (shearCurve s t W)) :
    jpp W s t (resZ _ α) = jz W s t (resZ W (psi W s t α)) := by
  have : (jpp W s t).comp (resZ (shearCurve s t W)).toRingHom =
      (jz W s t).comp ((resZ W).toRingHom.comp (psi W s t)) := by
    refine AdjoinRoot.ringHom_ext ?_ ?_
    · refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · show jpp W s t (resZ _ (AdjoinRoot.of _ (C c))) =
          jz W s t (resZ W (psi W s t (AdjoinRoot.of _ (C c))))
        rw [z_of_C, AlgHom.commutes, jpp_alg, psi_alg, AlgHom.commutes, jz_alg]
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, resZ_of,
          zBase_X, psi_of, psiBase, coe_eval₂RingHom, eval₂_X, map_sub, map_mul, AlgHom.commutes,
          resZ_root]
        rw [ovY, jpp_of, jppBase_T1, yppO]
        simp only [map_sub, map_mul]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, resZ_root,
        psi_root, jpp_root]
  exact congrArg (· α) this

/-! #### The chart at infinity of the sheared curve maps to `Bg` -/

/-- `1/g` in `Bg`. -/
def ginv : (BgRing W s t)ˣ := (ig_g_unit W s t).unit⁻¹

lemma ig_g_mul_ginv : ig W s t (bg W s t) * (ginv W s t : BgRing W s t) = 1 := by
  rw [ginv, IsUnit.mul_val_inv]

lemma jg_ginv : jg W s t (ginv W s t) = ginvT W s t := rfl

/-- Base map of `beta`: `z'' ↦ z/g`. -/
def betaBase : k[X] →+* BgRing W s t :=
  Polynomial.eval₂RingHom ((ig W s t).comp (algebraMap k (YRing W)))
    (ig W s t (bz W) * (ginv W s t : BgRing W s t))

lemma beta_eval₂_root :
    (yPoly (shearCurve s t W)).eval₂ (betaBase W s t)
      (ig W s t (bx W) * (ginv W s t : BgRing W s t)) = 0 := by
  simp only [yPoly, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
  simp only [betaBase, coe_eval₂RingHom, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
    RingHom.comp_apply]
  rw [shear_a₁, shear_a₂, shear_a₃, shear_a₄, shear_a₆]
  have hg : ig W s t (1 - algebraMap k _ s * bx W - algebraMap k _ t * bz W) *
      (ginv W s t : BgRing W s t) = 1 := ig_g_mul_ginv W s t
  have hG := congrArg (ig W s t) (y_relation W)
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_zero] at hg hG ⊢
  set X' := ig W s t (bx W)
  set Z := ig W s t (bz W)
  set gi : BgRing W s t := (ginv W s t : BgRing W s t)
  set A1 := ig W s t (algebraMap k _ W.a₁)
  set A3 := ig W s t (algebraMap k _ W.a₃)
  set Ss := ig W s t (algebraMap k _ s)
  set Tt := ig W s t (algebraMap k _ t)
  linear_combination (gi ^ 2 * X' * Z * A1 + gi ^ 2 * X' * Z * Ss + gi ^ 2 * Z ^ 2 * A3 +
    gi ^ 2 * Z ^ 2 * Tt + gi ^ 2 * Z + gi * Z) * hg + gi ^ 3 * hG

/-- The chart at infinity of the sheared curve, restricted to `D₊(Y) ∩ D₊(Y'')`:
`x'' ↦ x'/g`, `z'' ↦ z/g`. -/
def beta : YRing (shearCurve s t W) →+* BgRing W s t :=
  AdjoinRoot.lift (betaBase W s t) (ig W s t (bx W) * (ginv W s t : BgRing W s t))
    (beta_eval₂_root W s t)

lemma beta_of (p : k[X]) : beta W s t (AdjoinRoot.of _ p) = betaBase W s t p :=
  AdjoinRoot.lift_of (h := beta_eval₂_root W s t)

lemma beta_root : beta W s t (AdjoinRoot.root _) = ig W s t (bx W) * (ginv W s t : BgRing W s t) :=
  AdjoinRoot.lift_root (h := beta_eval₂_root W s t)

/-- Compatibility on `D₊(Y'')`. -/
lemma jpp_resY (β : YRing (shearCurve s t W)) :
    jpp W s t (resY _ β) = jg W s t (beta W s t β) := by
  have : (jpp W s t).comp (resY (shearCurve s t W)).toRingHom = (jg W s t).comp (beta W s t) := by
    refine AdjoinRoot.ringHom_ext ?_ ?_
    · refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · show jpp W s t (resY _ (AdjoinRoot.of _ (C c))) =
          jg W s t (beta W s t (AdjoinRoot.of _ (C c)))
        rw [y_of_C, AlgHom.commutes, jpp_alg, show (algebraMap k (YRing (shearCurve s t W)) c) =
          AdjoinRoot.of _ (C c) from rfl, beta_of, betaBase, coe_eval₂RingHom, eval₂_C,
          RingHom.comp_apply, jg_ig]
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, resY_of, yBase,
          coe_eval₂RingHom, eval₂_X, beta_of, betaBase, map_mul, jg_ig, jg_ginv]
        rw [ovY, jpp_of, jppBase_Tneg1]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, resY_root,
        map_mul, jpp_root, beta_root, jg_ig, jg_ginv]
      rw [ovY, jpp_of, jppBase_Tneg1, jz_root]
      have h1 := iT_z_mul_zinv W s t
      linear_combination (iT W s t (bx W) * ginvT W s t) * h1
  exact congrArg (· β) this

/-! #### The two generators differ by a function regular on `D₊(Y) ∩ D₊(Y'')` -/

/-- `(s q + t x'²)/g ∈ Bg`. -/
def bxi : BgRing W s t :=
  ig W s t (algebraMap k _ s * bq W + algebraMap k _ t * bx W ^ 2) * (ginv W s t : BgRing W s t)

lemma jpp_xi_sub_jz_xi :
    jpp W s t (ovBasis (shearCurve s t W) i₀) - jz W s t (ovBasis W i₀) = jg W s t (bxi W s t) := by
  rw [xi_eq, xi_eq, map_mul, map_mul, map_pow, map_pow, ovY, ovY, jpp_of, jppBase_Tneg1, jpp_root,
    jz_of, jzBase_Tneg1, jz_root, bxi, map_mul, jg_ig, jg_ginv]
  have hz := iT_z_mul_zinv W s t
  have hg : iT W s t (1 - algebraMap k _ s * bx W - algebraMap k _ t * bz W) * ginvT W s t = 1 :=
    iT_g_mul_ginvT W s t
  have hq := congrArg (iT W s t) (bx_cube W)
  simp only [map_add, map_sub, map_mul, map_pow, map_one] at hg hq ⊢
  set X' := iT W s t (bx W)
  set Z := iT W s t (bz W)
  set zi : TRing W s t := (zinv W s t : TRing W s t)
  set gi := ginvT W s t
  set Q := iT W s t (bq W)
  set Ss := iT W s t (algebraMap k _ s)
  set Tt := iT W s t (algebraMap k _ t)
  linear_combination (X' ^ 2 * zi * (gi - 1) + Ss * Q * gi + Tt * X' ^ 2 * gi) * hz +
    (X' ^ 2 * zi) * hg + (Ss * zi * gi) * hq


/-! ### Cover independence of `H¹` -/

/-- `v ∈ O(D₊Z ∩ D₊Y)` and `v'' ∈ O(D₊Z ∩ D₊Y'')` define the same class on the refinement:
their difference on the triple intersection is a `D₊(Z)`-regular plus a
`D₊(Y) ∩ D₊(Y'')`-regular function. -/
def ShearRel (v : OvRing W) (v'' : OvRing (shearCurve s t W)) : Prop :=
  ∃ (a : ZRing W) (b : BgRing W s t), jz W s t v - jpp W s t v'' = jz W s t (resZ W a) + jg W s t b

/-- The sheaf condition of `Spec B` for `{D(z), D(g)}`, specialised. -/
lemma glue_shear (v : OvRing W) (w : BgRing W s t) (h : jz W s t v = jg W s t w) :
    ∃ c : YRing W, resY W c = v := by
  obtain ⟨c, hc, -⟩ := glue_two (bz W) (bg W s t) (isCoprime_z_g W s t) (resY W).toRingHom
    (resY_bz_unit W) (ov_surj_resY W) (ig W s t) (ig_g_unit W s t)
    (fun w => IsLocalization.Away.surj (bg W s t) w) (iT W s t)
    (fun a b hab => IsLocalization.Away.exists_of_eq (bz W * bg W s t) hab)
    (jz W s t) (jz_comp_resY W s t) (jg W s t)
    (IsLocalization.Away.lift_comp (bg W s t) (iT_g_unit W s t)) v w h
  exact ⟨c, hc⟩

lemma sub_smul_xi_mem (v : OvRing W) :
    v - coeffXi W v • ovBasis W i₀ ∈ LinearMap.range (cechD W) := by
  rw [range_cechD, LinearMap.mem_ker, map_sub, map_smul, coeffXi_basis, if_pos rfl, smul_eq_mul,
    mul_one, sub_self]

/-- **Cover independence.** Classes that agree on the refinement have the same coordinate. -/
theorem coeffXi_eq_of_rel {v : OvRing W} {v'' : OvRing (shearCurve s t W)}
    (h : ShearRel W s t v v'') : coeffXi W v = coeffXi (shearCurve s t W) v'' := by
  set c := coeffXi (shearCurve s t W) v''
  obtain ⟨⟨α, β⟩, hαβ⟩ := sub_smul_xi_mem (shearCurve s t W) v''
  obtain ⟨a, b, hab⟩ := h
  simp only [cechD_apply] at hαβ
  have hv'' : v'' = c • ovBasis (shearCurve s t W) i₀ + (resZ _ α - resY _ β) := by
    rw [hαβ]; abel
  have key : jz W s t (v - c • ovBasis W i₀ - resZ W (psi W s t α) - resZ W a) =
      jg W s t (ig W s t (algebraMap k _ c) * bxi W s t - beta W s t β + b) := by
    have hx := jpp_xi_sub_jz_xi W s t
    rw [hv'', map_add, map_sub, jpp_smul, jpp_resZ, jpp_resY] at hab
    rw [map_sub, map_sub, map_sub, jz_smul, map_add, map_sub, map_mul, jg_ig, ← hx]
    linear_combination hab
  obtain ⟨c0, hc0⟩ := glue_shear W s t _ _ key
  have hmem : v - c • ovBasis W i₀ ∈ LinearMap.range (cechD W) :=
    ⟨(psi W s t α + a, -c0), by rw [cechD_apply, map_add, map_neg, hc0]; abel⟩
  rw [range_cechD, LinearMap.mem_ker, map_sub, map_smul, coeffXi_basis, if_pos rfl, smul_eq_mul,
    mul_one, sub_eq_zero] at hmem
  exact hmem

/-- Every class has a partner on the sheared cover. -/
theorem exists_rel (v : OvRing W) :
    ShearRel W s t v (coeffXi W v • ovBasis (shearCurve s t W) i₀) := by
  set c := coeffXi W v
  obtain ⟨⟨α, β⟩, hαβ⟩ := sub_smul_xi_mem W v
  simp only [cechD_apply] at hαβ
  refine ⟨α, -(ig W s t β) - ig W s t (algebraMap k _ c) * bxi W s t, ?_⟩
  have hv : v = c • ovBasis W i₀ + (resZ W α - resY W β) := by rw [hαβ]; abel
  have hx := jpp_xi_sub_jz_xi W s t
  rw [hv, map_add, map_sub, jz_smul, jpp_smul, jz_resY, map_sub, map_neg, map_mul, jg_ig, jg_ig,
    ← hx]
  ring

/-- **The comparison isomorphism `H¹(W) ≅ H¹(W'')` across the two covers.** -/
def h1Shear : H1 W ≃ₗ[k] H1 (shearCurve s t W) :=
  (h1Equiv W).trans (h1Equiv (shearCurve s t W)).symm

lemma h1Equiv_h1Shear (x : H1 W) :
    h1Equiv (shearCurve s t W) (h1Shear W s t x) = ((1 : kˣ) : k) * h1Equiv W x := by
  simp [h1Shear]

/-- `h1Shear` is induced by the refinement. -/
theorem h1Shear_mk_of_rel {v : OvRing W} {v'' : OvRing (shearCurve s t W)}
    (h : ShearRel W s t v v'') :
    h1Shear W s t (Submodule.Quotient.mk v) = Submodule.Quotient.mk v'' := by
  apply (h1Equiv (shearCurve s t W)).injective
  rw [h1Shear, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, h1Equiv_mk, h1Equiv_mk,
    coeffXi_eq_of_rel W s t h]

/-- ... and it is the ONLY linear map compatible with the refinement. -/
theorem h1Shear_unique (e : H1 W →ₗ[k] H1 (shearCurve s t W))
    (he : ∀ v v'', ShearRel W s t v v'' →
      e (Submodule.Quotient.mk v) = Submodule.Quotient.mk v'') :
    e = (h1Shear W s t).toLinearMap := by
  refine LinearMap.ext fun x => ?_
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    rw [he v _ (exists_rel W s t v), LinearEquiv.coe_coe, h1Shear_mk_of_rel W s t (exists_rel W s t v)]

theorem h1Shear_xi : h1Shear W s t (xi W) = xi (shearCurve s t W) := by
  apply (h1Equiv (shearCurve s t W)).injective
  rw [h1Equiv_h1Shear, h1Equiv_xi, h1Equiv_xi, Units.val_one, one_mul]

/-! ### `H⁰`, `λ`, and invariance of the Mumford section -/

/-- The comparison on `H⁰` (global constants). -/
def h0Shear : H0 W ≃ₗ[k] H0 (shearCurve s t W) := (h0Equiv W).trans (h0Equiv (shearCurve s t W)).symm

lemma h0Shear_one0 : h0Shear W s t (one0 W) = one0 (shearCurve s t W) := by
  rw [h0Shear, LinearEquiv.trans_apply, h0Equiv_one0, LinearEquiv.symm_apply_eq, h0Equiv_one0]

/-- `h0Shear` is induced by the common chart: pulling back along `psi` recovers the original
function on `D₊(Z)`. -/
theorem psi_h0Shear (x : H0 W) : psi W s t (h0Shear W s t x).1.1 = x.1.1 := by
  have hx : x = h0Equiv W x • one0 W := by
    apply (h0Equiv W).injective
    rw [map_smul, h0Equiv_one0, smul_eq_mul, mul_one]
  have : h0Shear W s t x = h0Equiv W x • one0 (shearCurve s t W) := by
    conv_lhs => rw [hx]
    rw [map_smul, h0Shear_one0]
  rw [this]
  conv_rhs => rw [hx]
  show psi W s t (h0Equiv W x • (1 : ZRing (shearCurve s t W))) = h0Equiv W x • (1 : ZRing W)
  rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one, psi_alg]

/-- The map on `λ^{⊗12}` induced by the shear. -/
abbrev lambdaPow12Shear : lambdaPow12 W →ₗ[k] lambdaPow12 (shearCurve s t W) :=
  lambdaPow12MapOfEquivs (h0Shear W s t) (h1Shear W s t)

/-- **Shear invariance of the Mumford section.** -/
theorem mumfordSection_shear :
    lambdaPow12Shear W s t (mumfordSection W) = mumfordSection (shearCurve s t W) := by
  rw [lambdaPow12MapOfEquivs_mumfordSection _ _ (h0Shear_one0 W s t) 1 (h1Equiv_h1Shear W s t),
    mumfordSection, shear_Δ, inv_one, Units.val_one, one_pow, one_mul]

end ArithCoh.UniversalWeierstrass
