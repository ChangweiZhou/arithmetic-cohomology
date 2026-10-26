import RequestProject.Mumford.UniversalWeierstrass.Transport

/-!
# Translations `x ↦ x + r` and the invariance of the Mumford section

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` and the committed receipt.

For `r ∈ k`, `shiftCurve r W = (1, r, 0, 0) • W` is Mathlib's variable change. The isomorphism
`(X : Y : Z) ↦ (X + rZ : Y : Z)` fixes `Y` and `Z`, so it PRESERVES the standard cover
`{D₊(Z), D₊(Y)}`. On the overlap ring it is `ovShift : x ↦ x + r, y ↦ y`, and on the chart
at infinity `x' ↦ x' + r z`, `z ↦ z`. We prove that `ovShift` is compatible with both charts and
fixes the `x²y⁻¹`-coefficient. The only correction terms are `2r·x/y` and `r²/y`, which are
regular at infinity. Hence `xi ↦ xi`, and the Mumford section is invariant, since
`Δ` is translation invariant (Mathlib's `variableChange_Δ` with `u = 1`).

The remaining coordinate changes `y ↦ y + s x + t` move the line `Y = 0`, hence the
cover. They are NOT treated here; they need a refinement of the cover.
-/

open Polynomial
open LaurentPolynomial (T T_add T_zero)

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace ArithCoh.UniversalWeierstrass

variable {k : Type*} [CommRing k] [Nontrivial k]

/-- The variable change `(u, r, s, t) = (1, r, 0, 0)`. -/
def shiftChange (r : k) : WeierstrassCurve.VariableChange k := ⟨1, r, 0, 0⟩

/-- The translated Weierstrass curve (old `x` = new `x` + `r`). -/
def shiftCurve (r : k) (W : WeierstrassCurve k) : WeierstrassCurve k := shiftChange r • W

variable (W : WeierstrassCurve k) (r : k)

lemma shift_a₁ : (shiftCurve r W).a₁ = W.a₁ := by
  simp [shiftCurve, shiftChange, WeierstrassCurve.variableChange_a₁]
lemma shift_a₂ : (shiftCurve r W).a₂ = W.a₂ + 3 * r := by
  simp [shiftCurve, shiftChange, WeierstrassCurve.variableChange_a₂]
lemma shift_a₃ : (shiftCurve r W).a₃ = W.a₃ + r * W.a₁ := by
  simp [shiftCurve, shiftChange, WeierstrassCurve.variableChange_a₃]
lemma shift_a₄ : (shiftCurve r W).a₄ = W.a₄ + 2 * r * W.a₂ + 3 * r ^ 2 := by
  simp [shiftCurve, shiftChange, WeierstrassCurve.variableChange_a₄]
lemma shift_a₆ : (shiftCurve r W).a₆ = W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 := by
  simp [shiftCurve, shiftChange, WeierstrassCurve.variableChange_a₆]

lemma shift_Δ : (shiftCurve r W).Δ = W.Δ := by
  rw [shiftCurve, WeierstrassCurve.variableChange_Δ]
  simp [shiftChange]

/-! ### The translation on the overlap ring -/

lemma shift_eval₂_root :
    (ovPoly W).eval₂ (AdjoinRoot.of (ovPoly (shiftCurve r W)))
      (AdjoinRoot.root (ovPoly (shiftCurve r W)) + algebraMap k _ r) = 0 := by
  have h := ov_relation (shiftCurve r W)
  rw [shift_a₁, shift_a₂, shift_a₃, shift_a₄, shift_a₆] at h
  have hm : ∀ x, (ovPoly W).eval₂ (AdjoinRoot.of (ovPoly (shiftCurve r W))) x =
      (zPoly W).eval₂ (zBase (shiftCurve r W)) x := fun x => Polynomial.eval₂_map _ _ _
  rw [hm]
  simp only [zPoly, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
  simp only [map_sub, map_mul, map_pow, map_add, map_ofNat, zBase_C, zBase_X] at h ⊢
  linear_combination h

/-- The translation on the overlap ring, `x ↦ x + r`, `y ↦ y`. -/
def ovShift : OvRing W →ₐ[k] OvRing (shiftCurve r W) :=
  { AdjoinRoot.lift (AdjoinRoot.of (ovPoly (shiftCurve r W)))
      (AdjoinRoot.root (ovPoly (shiftCurve r W)) + algebraMap k _ r) (shift_eval₂_root W r) with
    commutes' := fun c => by
      change AdjoinRoot.lift _ _ _ (algebraMap k (OvRing W) c) = _
      rw [show algebraMap k (OvRing W) c = AdjoinRoot.of _ (LaurentPolynomial.C c) from rfl,
        AdjoinRoot.lift_of, ov_of_C] }

lemma ovShift_ovY (m : ℤ) : ovShift W r (ovY W m) = ovY (shiftCurve r W) m :=
  AdjoinRoot.lift_of (h := shift_eval₂_root W r)

lemma ovShift_root :
    ovShift W r (AdjoinRoot.root _) =
      AdjoinRoot.root (ovPoly (shiftCurve r W)) + algebraMap k _ r :=
  AdjoinRoot.lift_root (h := shift_eval₂_root W r)

lemma ovShift_basis (m : ℤ) (i : Fin 3) :
    ovShift W r (ovBasis W (m, i)) =
      ovY (shiftCurve r W) m * (AdjoinRoot.root (ovPoly (shiftCurve r W)) + algebraMap k _ r) ^
        (i : ℕ) := by
  rw [ovBasis_apply, map_mul, map_pow, ovShift_ovY, ovShift_root]

/-! ### Compatibility with the cover -/

lemma ovShift_resZ (f : ZRing W) :
    ∃ f' : ZRing (shiftCurve r W), ovShift W r (resZ W f) = resZ (shiftCurve r W) f' := by
  have hf : f ∈ Submodule.span k (Set.range (zBasis W)) := by
    rw [(zBasis W).span_eq]; trivial
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨n, i⟩, rfl⟩ := hx
    refine ⟨AdjoinRoot.of _ (X ^ n) * (AdjoinRoot.root _ + algebraMap k _ r) ^ (i : ℕ), ?_⟩
    rw [resZ_basis, ovShift_basis]
    simp only [map_mul, map_pow, map_add, resZ_of, resZ_root, AlgHom.commutes, zBase_X, ovY_pow,
      mul_one]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨f, hf⟩ := hx; obtain ⟨g, hg⟩ := hy
    exact ⟨f + g, by rw [map_add, map_add, hf, hg, map_add]⟩
  | smul c x _ hx =>
    obtain ⟨f, hf⟩ := hx
    exact ⟨c • f, by rw [map_smul, map_smul, hf, map_smul]⟩

lemma ovShift_resY (g : YRing W) :
    ∃ g' : YRing (shiftCurve r W), ovShift W r (resY W g) = resY (shiftCurve r W) g' := by
  have hg : g ∈ Submodule.span k (Set.range (yBasis W)) := by
    rw [(yBasis W).span_eq]; trivial
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨n, i⟩, rfl⟩ := hx
    refine ⟨AdjoinRoot.of _ (X ^ n) *
      (AdjoinRoot.root _ + algebraMap k _ r * AdjoinRoot.of _ X) ^ (i : ℕ), ?_⟩
    rw [resY_basis, ovShift_basis]
    simp only [map_mul, map_pow, map_add, resY_of, resY_root, AlgHom.commutes, yBase,
      coe_eval₂RingHom, eval₂_X, ovY_pow]
    rw [← add_mul, mul_pow, ovY_pow, show -(n : ℤ) - (i : ℕ) = n * -1 + (i : ℕ) * -1 by ring,
      ovY_add]
    ring
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨f, hf⟩ := hx; obtain ⟨g, hg⟩ := hy
    exact ⟨f + g, by rw [map_add, map_add, hf, hg, map_add]⟩
  | smul c x _ hx =>
    obtain ⟨f, hf⟩ := hx
    exact ⟨c • f, by rw [map_smul, map_smul, hf, map_smul]⟩

/-! ### The `x²y⁻¹`-coefficient is translation invariant -/

lemma coeffXi_ovShift (v : OvRing W) :
    coeffXi (shiftCurve r W) (ovShift W r v) = ((1 : kˣ) : k) * coeffXi W v := by
  have : (coeffXi (shiftCurve r W)) ∘ₗ (ovShift W r).toLinearMap = coeffXi W := by
    refine (ovBasis W).ext fun q => ?_
    obtain ⟨m, i⟩ := q
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      ovShift_basis, coeffXi_basis]
    set W' := shiftCurve r W
    have e0 : ovY W' m = ovBasis W' (m, 0) := by rw [ovBasis_apply]; simp
    have e1 : ovY W' m * AdjoinRoot.root (ovPoly W') = ovBasis W' (m, 1) := by
      rw [ovBasis_apply]; simp
    have e2 : ovY W' m * AdjoinRoot.root (ovPoly W') ^ 2 = ovBasis W' (m, 2) := by
      rw [ovBasis_apply]; rfl
    have q1 : ovY W' m * (AdjoinRoot.root (ovPoly W') + algebraMap k _ r) ^ 1 =
        ovBasis W' (m, 1) + r • ovBasis W' (m, 0) := by
      rw [← e0, ← e1, Algebra.smul_def]; ring
    have q2 : ovY W' m * (AdjoinRoot.root (ovPoly W') + algebraMap k _ r) ^ 2 =
        ovBasis W' (m, 2) + (2 * r) • ovBasis W' (m, 1) + (r ^ 2) • ovBasis W' (m, 0) := by
      rw [← e0, ← e1, ← e2, Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, map_ofNat]
      ring
    rcases i with ⟨_ | _ | _ | i, hi⟩
    · simp only [pow_zero, mul_one]
      rw [e0, coeffXi_basis]
      rfl
    · simp only [zero_add]
      rw [q1, map_add, map_smul, coeffXi_basis, coeffXi_basis]
      simp [i₀]
    · simp only [zero_add, Nat.reduceAdd]
      rw [q2, map_add, map_add, map_smul, map_smul, coeffXi_basis, coeffXi_basis,
        coeffXi_basis]
      simp [i₀]
    · omega
  rw [Units.val_one, one_mul]
  exact LinearMap.congr_fun this v

/-- The map on `λ(𝒪)^{⊗12}` induced by the translation. -/
abbrev lambdaPow12Shift : lambdaPow12 W →ₗ[k] lambdaPow12 (shiftCurve r W) :=
  lambdaPow12Map (ovShift W r) (ovShift_resZ W r) (ovShift_resY W r) 1 (coeffXi_ovShift W r)

theorem h1Shift_xi :
    h1Map (ovShift W r) (ovShift_resZ W r) (ovShift_resY W r) (xi W) = xi (shiftCurve r W) := by
  rw [h1Map_xi _ _ _ 1 (coeffXi_ovShift W r), Units.val_one, one_smul]

/-- **Translation invariance of the Mumford section.** -/
theorem mumfordSection_shift :
    lambdaPow12Shift W r (mumfordSection W) = mumfordSection (shiftCurve r W) := by
  rw [lambdaPow12Map_mumfordSection, mumfordSection, shift_Δ, inv_one, Units.val_one, one_pow,
    one_mul]

end ArithCoh.UniversalWeierstrass
