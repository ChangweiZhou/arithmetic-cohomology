import RequestProject.Mumford.UniversalWeierstrass.Cech

/-!
# The `𝔾ₘ`-action: scaling isomorphisms and the weight of `H¹(𝒪)`

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` and the committed receipt.

For a unit `u` of `k`, `scaleCurve u W = (u, 0, 0, 0) • W` is Mathlib's variable change
(`aᵢ ↦ u⁻ⁱ aᵢ`). The curves `E_W` and `E_{scaleCurve u W}` are isomorphic via
`(X : Y : Z) ↦ (u²X : u³Y : Z)`, which PRESERVES the standard cover `{D₊(Z), D₊(Y)}`.
On the overlap ring it is the ring map `ovScale : x ↦ u²x, y ↦ u³y` constructed below.
We prove it is compatible with the cover, i.e. it maps the image of each chart ring
into the image of the corresponding chart ring (equivalently, since restrictions are
injective, it extends over both charts), and hence induces a map of Čech complexes and
of `H¹`.

Main result (`h1Equiv_h1Scale`): the induced map on `H¹` multiplies the coordinate by `u`;
i.e. `xi W = [x²/y] ↦ u · xi (scaleCurve u W)`. This is the weight `+1` of `H¹(𝒪)`
(`x²/y ↦ u⁴x²/(u³y)`), forced by the geometry, not supplied.
-/

open Polynomial
open LaurentPolynomial (T T_add T_zero)

noncomputable section

set_option linter.unusedSectionVars false

namespace ArithCoh.UniversalWeierstrass

variable {k : Type*} [CommRing k] [Nontrivial k]

/-- The variable change `(u, r, s, t) = (u, 0, 0, 0)`. -/
def scaleChange (u : kˣ) : WeierstrassCurve.VariableChange k := ⟨u, 0, 0, 0⟩

/-- The rescaled Weierstrass curve `aᵢ ↦ u⁻ⁱ aᵢ`. -/
def scaleCurve (u : kˣ) (W : WeierstrassCurve k) : WeierstrassCurve k := scaleChange u • W

variable (W : WeierstrassCurve k) (u : kˣ)

lemma scale_a₁ : W.a₁ = (u : k) * (scaleCurve u W).a₁ := by
  simp [scaleCurve, scaleChange, WeierstrassCurve.variableChange_a₁, ← mul_assoc]
lemma scale_a₂ : W.a₂ = (u : k) ^ 2 * (scaleCurve u W).a₂ := by
  simp [scaleCurve, scaleChange, WeierstrassCurve.variableChange_a₂, ← mul_assoc, ← mul_pow]
lemma scale_a₃ : W.a₃ = (u : k) ^ 3 * (scaleCurve u W).a₃ := by
  simp [scaleCurve, scaleChange, WeierstrassCurve.variableChange_a₃, ← mul_assoc, ← mul_pow]
lemma scale_a₄ : W.a₄ = (u : k) ^ 4 * (scaleCurve u W).a₄ := by
  simp [scaleCurve, scaleChange, WeierstrassCurve.variableChange_a₄, ← mul_assoc, ← mul_pow]
lemma scale_a₆ : W.a₆ = (u : k) ^ 6 * (scaleCurve u W).a₆ := by
  simp [scaleCurve, scaleChange, WeierstrassCurve.variableChange_a₆, ← mul_assoc, ← mul_pow]

/-- Mathlib's discriminant law, specialised: `Δ(scaleCurve u W) = u⁻¹² Δ(W)`. -/
lemma scale_Δ : (scaleCurve u W).Δ = ((u⁻¹ : kˣ) : k) ^ 12 * W.Δ :=
  WeierstrassCurve.variableChange_Δ W (scaleChange u)

/-! ### `y` as a unit -/

/-- `T` as a unit of `k[T, T⁻¹]`. -/
def tUnit : (LaurentPolynomial k)ˣ :=
  ⟨T 1, T (-1), by rw [← T_add]; simp [T_zero], by rw [← T_add]; simp [T_zero]⟩

lemma tUnit_zpow (m : ℤ) : ((tUnit (k := k)) ^ m : (LaurentPolynomial k)ˣ).val = T m := by
  induction m using Int.induction_on with
  | zero => simp [T_zero]
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih, show ((tUnit (k := k)) : LaurentPolynomial k) = T 1
      from rfl, ← T_add]
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih, show ((tUnit (k := k))⁻¹ : (LaurentPolynomial k)ˣ).val
      = T (-1) from rfl, ← T_add, sub_eq_add_neg]

/-! ### The scaling map of the overlap ring -/

/-- `u³ y` as a unit of the overlap ring of the rescaled curve. -/
def scaleYUnit : (OvRing (scaleCurve u W))ˣ :=
  Units.map (algebraMap k _).toMonoidHom (u ^ 3) *
    Units.map (AdjoinRoot.of (ovPoly (scaleCurve u W))).toMonoidHom tUnit

/-- Base map `k[y, y⁻¹] → OvRing (scaleCurve u W)`, `y ↦ u³ y`. -/
def scaleBase : LaurentPolynomial k →+* OvRing (scaleCurve u W) :=
  LaurentPolynomial.eval₂ (algebraMap k _) (scaleYUnit W u)

lemma scaleBase_T (m : ℤ) :
    scaleBase W u (T m) =
      algebraMap k _ (((u ^ (3 * m) : kˣ)) : k) * ovY (scaleCurve u W) m := by
  rw [scaleBase, LaurentPolynomial.eval₂_T, scaleYUnit, mul_zpow, Units.val_mul, ← map_zpow,
    ← map_zpow, ← zpow_natCast, ← zpow_mul]
  simp only [Units.coe_map, Nat.cast_ofNat]
  rw [tUnit_zpow]
  rfl

lemma scaleBase_C (c : k) : scaleBase W u (LaurentPolynomial.C c) = algebraMap k _ c := by
  rw [scaleBase, LaurentPolynomial.eval₂_C]

lemma scale_eval₂_root :
    (ovPoly W).eval₂ (scaleBase W u)
      (algebraMap k _ ((u : k) ^ 2) * AdjoinRoot.root (ovPoly (scaleCurve u W))) = 0 := by
  have h := ov_relation (scaleCurve u W)
  have hm : ∀ x, (ovPoly W).eval₂ (scaleBase W u) x =
      (zPoly W).eval₂ ((scaleBase W u).comp Polynomial.toLaurent) x := fun x =>
    Polynomial.eval₂_map _ _ _
  rw [hm]
  have hT : (scaleBase W u).comp Polynomial.toLaurent X =
      algebraMap k _ ((u : k) ^ 3) * ovY (scaleCurve u W) 1 := by
    rw [RingHom.comp_apply, Polynomial.toLaurent_X, scaleBase_T, mul_one,
      show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, Units.val_pow_eq_pow_val, map_pow]
  have hC : ∀ c : k, (scaleBase W u).comp Polynomial.toLaurent (C c) = algebraMap k _ c := by
    intro c; rw [RingHom.comp_apply, Polynomial.toLaurent_C, scaleBase_C]
  simp only [zPoly, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
  simp only [map_sub, map_mul, map_pow, hT, hC]
  rw [scale_a₁ W u, scale_a₂ W u, scale_a₃ W u, scale_a₄ W u, scale_a₆ W u]
  simp only [map_mul, map_pow]
  linear_combination (algebraMap k (OvRing (scaleCurve u W)) (u : k)) ^ 6 * h

/-- The scaling isomorphism on the overlap ring, `x ↦ u² x`, `y ↦ u³ y`. -/
def ovScale : OvRing W →ₐ[k] OvRing (scaleCurve u W) :=
  { AdjoinRoot.lift (scaleBase W u)
      (algebraMap k _ ((u : k) ^ 2) * AdjoinRoot.root (ovPoly (scaleCurve u W)))
      (scale_eval₂_root W u) with
    commutes' := fun c => by
      change AdjoinRoot.lift _ _ _ (algebraMap k (OvRing W) c) = _
      rw [show algebraMap k (OvRing W) c = AdjoinRoot.of _ (LaurentPolynomial.C c) from rfl,
        AdjoinRoot.lift_of, scaleBase_C] }

lemma ovScale_ovY (m : ℤ) :
    ovScale W u (ovY W m) =
      algebraMap k _ (((u ^ (3 * m) : kˣ)) : k) * ovY (scaleCurve u W) m := by
  rw [ovY]
  exact (AdjoinRoot.lift_of (h := scale_eval₂_root W u)).trans (scaleBase_T W u m)

lemma ovScale_root :
    ovScale W u (AdjoinRoot.root _) =
      algebraMap k _ ((u : k) ^ 2) * AdjoinRoot.root (ovPoly (scaleCurve u W)) :=
  AdjoinRoot.lift_root (h := scale_eval₂_root W u)

/-- On monomials: `x^i y^m ↦ u^(3m + 2i) x^i y^m`. -/
lemma ovScale_basis (m : ℤ) (i : Fin 3) :
    ovScale W u (ovBasis W (m, i)) =
      (((u ^ (3 * m + 2 * (i : ℕ)) : kˣ)) : k) • ovBasis (scaleCurve u W) (m, i) := by
  rw [ovBasis_apply, ovBasis_apply, map_mul, map_pow, ovScale_ovY, ovScale_root, mul_pow,
    Algebra.smul_def, zpow_add, Units.val_mul, map_mul]
  have e : ((u ^ (2 * ((i : ℕ) : ℤ)) : kˣ) : k) = ((u : k) ^ 2) ^ (i : ℕ) := by
    rw [show (2 * ((i : ℕ) : ℤ)) = ((2 * (i : ℕ) : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      Units.val_pow_eq_pow_val, pow_mul]
  rw [e]
  simp only [map_pow]
  ring

/-! ### Compatibility with the cover, and the induced map on `H¹` -/

/-- The scaling isomorphism maps functions regular on `D₊(Z)` to functions regular on `D₊(Z)`. -/
lemma ovScale_resZ (f : ZRing W) :
    ∃ f' : ZRing (scaleCurve u W), ovScale W u (resZ W f) = resZ (scaleCurve u W) f' := by
  have hf : f ∈ Submodule.span k (Set.range (zBasis W)) := by
    rw [(zBasis W).span_eq]; trivial
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨n, i⟩, rfl⟩ := hx
    refine ⟨(((u ^ (3 * (n : ℤ) + 2 * (i : ℕ)) : kˣ)) : k) • zBasis (scaleCurve u W) (n, i), ?_⟩
    rw [resZ_basis, ovScale_basis, map_smul, resZ_basis]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨f, hf⟩ := hx; obtain ⟨g, hg⟩ := hy
    exact ⟨f + g, by rw [map_add, map_add, hf, hg, map_add]⟩
  | smul c x _ hx =>
    obtain ⟨f, hf⟩ := hx
    exact ⟨c • f, by rw [map_smul, map_smul, hf, map_smul]⟩

/-- The scaling isomorphism maps functions regular on `D₊(Y)` to functions regular on `D₊(Y)`. -/
lemma ovScale_resY (g : YRing W) :
    ∃ g' : YRing (scaleCurve u W), ovScale W u (resY W g) = resY (scaleCurve u W) g' := by
  have hg : g ∈ Submodule.span k (Set.range (yBasis W)) := by
    rw [(yBasis W).span_eq]; trivial
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨n, i⟩, rfl⟩ := hx
    refine ⟨(((u ^ (3 * (-(n : ℤ) - (i : ℕ)) + 2 * (i : ℕ)) : kˣ)) : k) •
      yBasis (scaleCurve u W) (n, i), ?_⟩
    rw [resY_basis, ovScale_basis, map_smul, resY_basis]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨f, hf⟩ := hx; obtain ⟨g, hg⟩ := hy
    exact ⟨f + g, by rw [map_add, map_add, hf, hg, map_add]⟩
  | smul c x _ hx =>
    obtain ⟨f, hf⟩ := hx
    exact ⟨c • f, by rw [map_smul, map_smul, hf, map_smul]⟩

lemma ovScale_range_le :
    LinearMap.range (cechD W) ≤
      (LinearMap.range (cechD (scaleCurve u W))).comap (ovScale W u).toLinearMap := by
  rintro _ ⟨⟨f, g⟩, rfl⟩
  obtain ⟨f', hf⟩ := ovScale_resZ W u f
  obtain ⟨g', hg⟩ := ovScale_resY W u g
  refine ⟨(f', g'), ?_⟩
  simp only [cechD_apply, AlgHom.toLinearMap_apply, map_sub, hf, hg]

/-- The map on `H¹(𝒪)` induced by the scaling isomorphism of Čech complexes. -/
def h1Scale : H1 W →ₗ[k] H1 (scaleCurve u W) :=
  (LinearMap.range (cechD W)).mapQ _ (ovScale W u).toLinearMap (ovScale_range_le W u)

/-- The `x² y⁻¹`-coefficient has weight one: `x²/y ↦ u⁴x²/(u³y)`. -/
lemma coeffXi_ovScale (v : OvRing W) :
    coeffXi (scaleCurve u W) (ovScale W u v) = (u : k) * coeffXi W v := by
  have : (coeffXi (scaleCurve u W)) ∘ₗ (ovScale W u).toLinearMap = (u : k) • coeffXi W := by
    refine (ovBasis W).ext fun q => ?_
    obtain ⟨m, i⟩ := q
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      ovScale_basis, map_smul, coeffXi_basis, LinearMap.smul_apply, smul_eq_mul]
    by_cases h : (m, i) = i₀
    · simp only [i₀, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [i₀]
    · simp [h]
  exact LinearMap.congr_fun this v

/-- **Weight of `H¹(𝒪)`.** The scaling isomorphism acts on `H¹ ≅ k` as multiplication by `u`;
in particular `xi W ↦ u • xi (scaleCurve u W)`. -/
theorem h1Equiv_h1Scale (x : H1 W) :
    h1Equiv (scaleCurve u W) (h1Scale W u x) = (u : k) * h1Equiv W x := by
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    rw [h1Scale, Submodule.mapQ_apply, h1Equiv_mk, h1Equiv_mk, AlgHom.toLinearMap_apply,
      coeffXi_ovScale]

theorem h1Scale_xi : h1Scale W u (xi W) = (u : k) • xi (scaleCurve u W) := by
  apply (h1Equiv (scaleCurve u W)).injective
  rw [h1Equiv_h1Scale, h1Equiv_xi, map_smul, h1Equiv_xi, smul_eq_mul]

end ArithCoh.UniversalWeierstrass
