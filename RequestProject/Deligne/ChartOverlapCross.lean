import RequestProject.Deligne.ChartOverlapSide
import RequestProject.Deligne.ChartIota

/-!
# A06 M11c: the two charts' generic algebras agree, `L₁ ≃ L₀`, and `ω/dx = −y² ω/dy`

For `A₀₁ = A₀[1/x] = A₁[1/y]` with `x y = 1`:
* `cross_poly`: `p(y) ↦ p(1/x)` (`jinv`);
* **`betaL : L₁ ≃+* L₀`**, `crossHom_K` (`β` is `ι`-semilinear over `k(X)`);
* **`trace_betaL`**: `Tr_{L₀/k(X)}(β v) = ι(Tr_{L₁/k(X)} v)` (`Algebra.trace_eq_of_equiv_equiv`);
* **`nu01_map1`**: `ν₀₁(ω) = −β(y)² β(ω/dy)` for `ω ∈ Ω_{A₁/k}` (`nu_unique` for `A₁`, `d(xy) = 0`).
-/

noncomputable section
set_option linter.unusedSectionVars false
open Polynomial
universe u
namespace ArithCoh.Deligne.A06.LC
open ArithCoh.Deligne.A06.MK

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {A0 : Type u} [CommRing A0] [Algebra k A0] [Algebra k[X] A0] [IsScalarTower k k[X] A0]
  [Module.Finite k[X] A0] [Module.Free k[X] A0]
  {A1 : Type u} [CommRing A1] [Algebra k A1] [Algebra k[X] A1] [IsScalarTower k k[X] A1]
  {A01 : Type u} [CommRing A01] [Algebra k A01] [Algebra A0 A01] [IsScalarTower k A0 A01]
  [Algebra A1 A01] [IsScalarTower k A1 A01] [IsLocalization.Away (algebraMap k[X] A0 X) A01]
  (hxy : algebraMap A0 A01 (algebraMap k[X] A0 X) * algebraMap A1 A01 (algebraMap k[X] A1 X) = 1)

local notation "K" => FractionRing k[X]

lemma algebraMap_C_A {B : Type u} [CommRing B] [Algebra k B] [Algebra k[X] B] [IsScalarTower k k[X] B]
    (c : k) : algebraMap k[X] B (C c) = algebraMap k B c := by
  rw [IsScalarTower.algebraMap_apply k k[X] B, Polynomial.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply]

lemma algebraMap_xL (A : Type u) [CommRing A] [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A] :
    algebraMap A (Lf k A) (algebraMap k[X] A X) = algebraMap K (Lf k A) (XK k) := by
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k[X] K (Lf k A)]

include hxy in
/-- `p(y) ↦ p(1/x)`: on `k[X]`, `A₁ → A₀₁ → L₀` is `algebraMap ∘ jinv`. -/
lemma cross_poly (p : k[X]) :
    tauL (k := k) A0 A01 (algebraMap A1 A01 (algebraMap k[X] A1 p)) = algebraMap K (Lf k A0) (jinv k p) := by
  have : (tauL (k := k) A0 A01).comp ((algebraMap A1 A01).comp (algebraMap k[X] A1)) =
      (algebraMap K (Lf k A0)).comp (jinv k) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.comp_apply, algebraMap_C_A, jinv_C]
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k A0 A01, tauL_algebraMap,
        ← algebraMap_C_A, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k[X] K (Lf k A0),
        algebraMap_C_K]
    · simp only [RingHom.comp_apply, jinv_X]
      have h1 := congrArg (tauL (k := k) A0 A01) hxy
      rw [map_mul, map_one, tauL_algebraMap, algebraMap_xL] at h1
      have h2 : algebraMap K (Lf k A0) (XK k) * algebraMap K (Lf k A0) (XK k)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ (XK_ne_zero k), map_one]
      exact (left_inv_eq_right_inv (by rw [mul_comm]; exact h1) h2)
  exact congrArg (· p) this

include hxy in
lemma isUnit_cross (y : Algebra.algebraMapSubmonoid A1 (nonZeroDivisors k[X])) :
    IsUnit (((tauL (k := k) A0 A01).comp (algebraMap A1 A01)) y) := by
  obtain ⟨_, p, hp, rfl⟩ := y
  rw [RingHom.comp_apply, cross_poly hxy]
  exact (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (jinv_injective k)).mpr
    (nonZeroDivisors.ne_zero hp))).map _

/-- **`L₁ → L₀`**, the ring map extending `A₁ → A₀₁ → L₀` (`y ↦ 1/x`). -/
def crossHom : Lf k A1 →+* Lf k A0 := IsLocalization.lift (isUnit_cross hxy)

lemma crossHom_algebraMap (a : A1) :
    crossHom hxy (algebraMap A1 (Lf k A1) a) = tauL (k := k) A0 A01 (algebraMap A1 A01 a) :=
  IsLocalization.lift_eq _ a

/-- `crossHom` intertwines `ι` on `k(X)`. -/
lemma crossHom_K (q : K) :
    crossHom hxy (algebraMap K (Lf k A1) q) = algebraMap K (Lf k A0) (iotaK k q) := by
  have : (crossHom hxy).comp (algebraMap K (Lf k A1)) = (algebraMap K (Lf k A0)).comp (iotaKHom k) := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors k[X]) (RingHom.ext fun p => ?_)
    simp only [RingHom.comp_apply, iotaKHom_algebraMap]
    rw [← IsScalarTower.algebraMap_apply k[X] K (Lf k A1), IsScalarTower.algebraMap_apply k[X] A1 (Lf k A1),
      crossHom_algebraMap, cross_poly hxy]
  exact congrArg (· q) this

variable [IsLocalization.Away (algebraMap k[X] A1 X) A01] [Module.Finite k[X] A1] [Module.Free k[X] A1]

include hxy in
lemma hyx : algebraMap A1 A01 (algebraMap k[X] A1 X) * algebraMap A0 A01 (algebraMap k[X] A0 X) = 1 := by
  rw [mul_comm]; exact hxy

include hxy in
/-- `crossHom` composed with `τ₀ : A₀₁ → L₀` in the reverse direction is `τ₁`. -/
lemma crossHom_comp_tauL : (crossHom (hyx hxy)).comp (tauL (k := k) A0 A01) = tauL (k := k) A1 A01 := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (algebraMap k[X] A0 X)) (RingHom.ext fun a => ?_)
  simp only [RingHom.comp_apply, tauL_algebraMap, crossHom_algebraMap]

/-- **`β : L₁ ≃ L₀`** (both are `A₀₁ ⊗ k(x)`). -/
def betaL : Lf k A1 ≃+* Lf k A0 :=
  RingEquiv.ofRingHom (crossHom hxy) (crossHom (hyx hxy))
    (IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid A0 (nonZeroDivisors k[X]))
      (RingHom.ext fun a => by
        simp only [RingHom.comp_apply, RingHom.id_apply, crossHom_algebraMap]
        rw [← RingHom.comp_apply (crossHom hxy), crossHom_comp_tauL (hyx hxy), tauL_algebraMap]))
    (IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid A1 (nonZeroDivisors k[X]))
      (RingHom.ext fun a => by
        simp only [RingHom.comp_apply, RingHom.id_apply, crossHom_algebraMap]
        rw [← RingHom.comp_apply (crossHom (hyx hxy)), crossHom_comp_tauL hxy, tauL_algebraMap]))

lemma betaL_apply (v : Lf k A1) : betaL hxy v = crossHom hxy v := rfl

/-- **Trace under `β`**: `Tr_{L₀/k(X)}(β v) = ι(Tr_{L₁/k(X)} v)`. -/
theorem trace_betaL (v : Lf k A1) :
    Algebra.trace K (Lf k A0) (betaL hxy v) = iotaK k (Algebra.trace K (Lf k A1) v) := by
  have h := Algebra.trace_eq_of_equiv_equiv (iotaK k) (betaL hxy)
    (RingHom.ext fun q => (crossHom_K hxy q).symm) v
  rw [h, iotaK_symm_apply, iotaK_apply, iotaKHom_iotaKHom]

variable (hA0 : LocCyc k A0) (hA1 : LocCyc k A1)

include hxy in
lemma tau_xy : algebraMap A0 (Lf k A0) (algebraMap k[X] A0 X) *
    tauL (k := k) A0 A01 (algebraMap A1 A01 (algebraMap k[X] A1 X)) = 1 := by
  have h := congrArg (tauL (k := k) A0 A01) hxy
  rwa [map_mul, map_one, tauL_algebraMap] at h

/-- **`ω/dx = −y² · ω/dy` on the overlap** (uniqueness of `ω/dy`, `dy = −x⁻² dx`):
`ν₀₁(ω) = −β(y)² β(ω/dy)` for `ω ∈ Ω_{A₁/k}`. -/
theorem nu01_map1 (ω : Ω[A1⁄k]) :
    nu01 hA0 A01 (KaehlerDifferential.map k k A1 A01 ω) =
      -(betaL hxy (algebraMap A1 (Lf k A1) (algebraMap k[X] A1 X))) ^ 2 * betaL hxy (nu hA1 ω) := by
  set xL := algebraMap A0 (Lf k A0) (algebraMap k[X] A0 X)
  set t := tauL (k := k) A0 A01 (algebraMap A1 A01 (algebraMap k[X] A1 X))
  have hxt : xL * t = 1 := tau_xy hxy
  have hγ : ∀ a : A1, crossHom (hyx hxy) (tauL (k := k) A0 A01 (algebraMap A1 A01 a)) =
      algebraMap A1 (Lf k A1) a := fun a => by
    rw [← RingHom.comp_apply, crossHom_comp_tauL hxy, tauL_algebraMap]
  let ν' : Ω[A1⁄k] →ₗ[A1] Lf k A1 :=
    { toFun := fun ω => -crossHom (hyx hxy) (xL ^ 2 * nu01 hA0 A01 (KaehlerDifferential.map k k A1 A01 ω))
      map_add' := fun ω η => by simp only [map_add, mul_add, neg_add]
      map_smul' := fun a ω => by
        rw [LinearMap.map_smul, ← algebraMap_smul A01 a, nu01_smul, RingHom.id_apply, Algebra.smul_def,
          map_mul, map_mul, map_mul, hγ]
        ring }
  have hdy : ν' (KaehlerDifferential.D k A1 (algebraMap k[X] A1 X)) = 1 := by
    have hl := congrArg (nu01 hA0 A01) (congrArg (KaehlerDifferential.D k A01) hxy)
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, map_zero, map_add, nu01_smul, nu01_smul,
      ← KaehlerDifferential.map_D k k A0 A01, nu01_map, nu_dx, tauL_algebraMap, mul_one] at hl
    change -crossHom (hyx hxy) (xL ^ 2 * nu01 hA0 A01
      (KaehlerDifferential.map k k A1 A01 (KaehlerDifferential.D k A1 _))) = 1
    rw [KaehlerDifferential.map_D]
    have : xL ^ 2 * nu01 hA0 A01 (KaehlerDifferential.D k A01 (algebraMap A1 A01 (algebraMap k[X] A1 X))) = -1 := by
      linear_combination xL * hl - hxt
    rw [this, map_neg, map_one, neg_neg]
  have hν := congrArg (fun F => betaL hxy (F ω)) (nu_unique hA1 ν' hdy)
  simp only [LinearMap.coe_mk, AddHom.coe_mk, ν'] at hν
  rw [map_neg, show betaL hxy (crossHom (hyx hxy) _) = _ from (betaL hxy).apply_symm_apply _] at hν
  rw [← hν, betaL_apply, crossHom_algebraMap]
  linear_combination (-(xL * t + 1) * nu01 hA0 A01 (KaehlerDifferential.map k k A1 A01 ω)) * hxt

end ArithCoh.Deligne.A06.LC
