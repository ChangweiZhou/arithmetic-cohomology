import RequestProject.Mumford.UniversalWeierstrass.Scaling

/-!
# Base change of the Čech model, and the universal property of `Wuniv`

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` and the committed receipt.

For a ring map `f : k → k'`, the base-changed curve `W.map f` has overlap ring
`OvRing (W.map f)`, and `f` induces an `f`-semilinear ring map `ovBC f W` of overlap rings
(`x ↦ x`, `y ↦ y`). It is compatible with both charts, so it induces an `f`-semilinear map
`h1BC` on `H¹`, with

* `h1BC_xi`: `xi W ↦ xi (W.map f)`;
* `h1Equiv_h1BC`: the `H¹`-coordinate is natural, `h1Equiv (W.map f) ∘ h1BC = f ∘ h1Equiv W`.

Together with `WeierstrassCurve.map_Δ` (`Δ (W.map f) = f Δ_W`) this says that the data
defining the Mumford section (the generator of `H¹`, hence of `λ`, and `Δ`) are
compatible with base change. `classify W : ℤ[a₁,…,a₆] → k` is the classifying map, and
`Wuniv.map (classify W) = W` (`Wuniv_map_classify`). So every Weierstrass curve over every
ring is a pullback of the universal one.

Not done here: the `k'`-linear base-change ISOMORPHISM `k' ⊗ λ(W) ≅ λ(W.map f)` on the
determinant line itself (only the generators are matched).
-/

open Polynomial
open LaurentPolynomial (T T_add T_zero)

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace ArithCoh.UniversalWeierstrass

variable {k k' : Type*} [CommRing k] [Nontrivial k] [CommRing k'] [Nontrivial k']
  (f : k →+* k') (W : WeierstrassCurve k)

/-- Base map `k[y,y⁻¹] → OvRing (W.map f)`. -/
def bcBase : LaurentPolynomial k →+* OvRing (W.map f) :=
  LaurentPolynomial.eval₂ ((algebraMap k' _).comp f)
    (Units.map (AdjoinRoot.of (ovPoly (W.map f))).toMonoidHom tUnit)

lemma bcBase_T (m : ℤ) : bcBase f W (T m) = ovY (W.map f) m := by
  rw [bcBase, LaurentPolynomial.eval₂_T, ← map_zpow]
  simp only [Units.coe_map]
  rw [tUnit_zpow]
  rfl

lemma bcBase_C (c : k) : bcBase f W (LaurentPolynomial.C c) = algebraMap k' _ (f c) := by
  rw [bcBase, LaurentPolynomial.eval₂_C, RingHom.comp_apply]

lemma bc_eval₂_root :
    (ovPoly W).eval₂ (bcBase f W) (AdjoinRoot.root (ovPoly (W.map f))) = 0 := by
  have h := ov_relation (W.map f)
  have hm : ∀ x, (ovPoly W).eval₂ (bcBase f W) x =
      (zPoly W).eval₂ ((bcBase f W).comp Polynomial.toLaurent) x := fun x =>
    Polynomial.eval₂_map _ _ _
  have hT : (bcBase f W).comp Polynomial.toLaurent X = ovY (W.map f) 1 := by
    rw [RingHom.comp_apply, Polynomial.toLaurent_X, bcBase_T]
  have hC : ∀ c : k, (bcBase f W).comp Polynomial.toLaurent (C c) = algebraMap k' _ (f c) := by
    intro c; rw [RingHom.comp_apply, Polynomial.toLaurent_C, bcBase_C]
  rw [hm]
  simp only [zPoly, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
  simp only [map_sub, map_mul, map_pow, hT, hC]
  simpa only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] using h

/-- The base-change ring map of overlap rings. -/
def ovBCRing : OvRing W →+* OvRing (W.map f) :=
  AdjoinRoot.lift (bcBase f W) (AdjoinRoot.root (ovPoly (W.map f))) (bc_eval₂_root f W)

lemma ovBCRing_algebraMap (c : k) :
    ovBCRing f W (algebraMap k (OvRing W) c) = algebraMap k' _ (f c) := by
  rw [show algebraMap k (OvRing W) c = AdjoinRoot.of _ (LaurentPolynomial.C c) from rfl,
    ovBCRing, AdjoinRoot.lift_of, bcBase_C]

/-- The base-change map of overlap rings, as an `f`-semilinear map. -/
def ovBC : OvRing W →ₛₗ[f] OvRing (W.map f) where
  toFun := ovBCRing f W
  map_add' := map_add _
  map_smul' c v := by
    rw [Algebra.smul_def, map_mul, ovBCRing_algebraMap, ← Algebra.smul_def]

lemma ovBC_apply (v : OvRing W) : ovBC f W v = ovBCRing f W v := rfl

lemma ovBC_ovY (m : ℤ) : ovBC f W (ovY W m) = ovY (W.map f) m :=
  (AdjoinRoot.lift_of (h := bc_eval₂_root f W)).trans (bcBase_T f W m)

lemma ovBC_root : ovBC f W (AdjoinRoot.root _) = AdjoinRoot.root (ovPoly (W.map f)) :=
  AdjoinRoot.lift_root (h := bc_eval₂_root f W)

lemma ovBC_basis (q : ℤ × Fin 3) : ovBC f W (ovBasis W q) = ovBasis (W.map f) q := by
  obtain ⟨m, i⟩ := q
  rw [ovBasis_apply, ovBasis_apply]
  have h1 : ovBC f W (ovY W m * AdjoinRoot.root (ovPoly W) ^ (i : ℕ)) =
      ovBC f W (ovY W m) * ovBC f W (AdjoinRoot.root (ovPoly W)) ^ (i : ℕ) := by
    rw [ovBC_apply, ovBC_apply, ovBC_apply, map_mul, map_pow]
  rw [h1, ovBC_ovY, ovBC_root]

/-! ### Chart compatibility and `H¹` -/

lemma ovBC_resZ (g : ZRing W) : ∃ g', ovBC f W (resZ W g) = resZ (W.map f) g' := by
  have hg : g ∈ Submodule.span k (Set.range (zBasis W)) := by
    rw [(zBasis W).span_eq]; trivial
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨n, i⟩, rfl⟩ := hx
    exact ⟨zBasis (W.map f) (n, i), by rw [resZ_basis, ovBC_basis, resZ_basis]⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, map_add, ha, hb, map_add]⟩
  | smul c x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨f c • a, by rw [map_smul, LinearMap.map_smulₛₗ, ha, map_smul]⟩

lemma ovBC_resY (g : YRing W) : ∃ g', ovBC f W (resY W g) = resY (W.map f) g' := by
  have hg : g ∈ Submodule.span k (Set.range (yBasis W)) := by
    rw [(yBasis W).span_eq]; trivial
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨n, i⟩, rfl⟩ := hx
    exact ⟨yBasis (W.map f) (n, i), by rw [resY_basis, ovBC_basis, resY_basis]⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, map_add, ha, hb, map_add]⟩
  | smul c x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨f c • a, by rw [map_smul, LinearMap.map_smulₛₗ, ha, map_smul]⟩

lemma ovBC_range_le :
    LinearMap.range (cechD W) ≤ (LinearMap.range (cechD (W.map f))).comap (ovBC f W) := by
  rintro _ ⟨⟨a, b⟩, rfl⟩
  obtain ⟨a', ha⟩ := ovBC_resZ f W a
  obtain ⟨b', hb⟩ := ovBC_resY f W b
  exact ⟨(a', b'), by simp only [cechD_apply, map_sub, ha, hb]⟩

/-- The `f`-semilinear base-change map on `H¹(𝒪)`. -/
def h1BC : H1 W →ₛₗ[f] H1 (W.map f) :=
  (LinearMap.range (cechD W)).mapQ _ (ovBC f W) (ovBC_range_le f W)

theorem h1BC_xi : h1BC f W (xi W) = xi (W.map f) := by
  rw [h1BC, xi, Submodule.mapQ_apply, ovBC_basis, xi]

/-- `f` as an `f`-semilinear map `k → k'`. -/
def fSemi : k →ₛₗ[f] k' where
  toFun := f
  map_add' := map_add f
  map_smul' c x := by simp [smul_eq_mul]

theorem coeffXi_ovBC (v : OvRing W) : coeffXi (W.map f) (ovBC f W v) = f (coeffXi W v) := by
  have : (coeffXi (W.map f)).comp (ovBC f W) = (fSemi f).comp (coeffXi W) := by
    refine (ovBasis W).ext fun q => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, ovBC_basis, coeffXi_basis, fSemi,
      LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> simp
  exact LinearMap.congr_fun this v

/-- Naturality of the `H¹`-coordinate under base change. -/
theorem h1Equiv_h1BC (x : H1 W) : h1Equiv (W.map f) (h1BC f W x) = f (h1Equiv W x) := by
  induction x using Submodule.Quotient.induction_on with
  | H v => rw [h1BC, Submodule.mapQ_apply, h1Equiv_mk, h1Equiv_mk, coeffXi_ovBC]

end ArithCoh.UniversalWeierstrass
