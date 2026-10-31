import RequestProject.Deligne.Noether.OrdDet
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! # Orders of sections and generic isomorphisms over a DVR (N12, item 1)

`R` a commutative ring, `L`, `L'` `R`-modules (lines, in applications).
* `lineOrd s = ℓ_R(L/Rs)`, the order of a section; `lineOrd_frame`: in a frame `τ : R ≃ L`,
  `lineOrd (τ c) = ord_R c` (Mathlib's `Ring.ord`). `lineOrd_equiv`: invariant under isomorphisms.
* `homOrd f = ℓ_R(L'/f L)`, the order of a morphism; `homOrd_frame`, `homOrd_comp` (additive
  under composition), `homOrd_equiv` (isomorphisms have order `0`).
* Over a DVR: `ord_uniformizer`, `ord_pow_uniformizer`, `ord_eq_addVal` (`ord_R = v` on
  `R ∖ 0`), `ord_ne_top_of_ne_zero`.
* **Generic isomorphisms** `ϖ^{-n} f` (`f : L → L'` with `f(τ1) = τ'(c)`, `c ≠ 0`): `genOrd f n =
  ℓ(L'/fL) − n ∈ ℤ`; `genOrd_smul_pow` (independent of the representative),
  `genOrd_comp` (additive under `∘`), `genOrd_tensor` (additive under `⊗`), `genOrd_equiv`.
-/

set_option autoImplicit false
open Module TensorProduct

namespace ArithCoh.Deligne.Noether

section Line

variable {R : Type*} [CommRing R]
variable {L L' L'' : Type*} [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R L']
  [AddCommGroup L''] [Module R L'']

/-- **The order of a section** `s` of an `R`-module `L`: the colength `ℓ_R(L / R s)`. -/
noncomputable def lineOrd (s : L) : ℕ∞ := Module.length R (L ⧸ R ∙ s)

/-- **The order of a morphism** `f : L → L'`: the colength `ℓ_R(L' / f L)`. -/
noncomputable def homOrd (f : L →ₗ[R] L') : ℕ∞ := Module.length R (L' ⧸ LinearMap.range f)

theorem lineOrd_equiv (e : L ≃ₗ[R] L') (s : L) : lineOrd (R := R) (e s) = lineOrd (R := R) s := by
  unfold lineOrd
  refine (Submodule.Quotient.equiv (R ∙ s) (R ∙ e s) e ?_).length_eq.symm
  rw [Submodule.map_span, Set.image_singleton]; rfl

/-- In a frame `τ : R ≃ L`, the order of `τ c` is `ord_R c`. -/
theorem lineOrd_frame (τ : R ≃ₗ[R] L) (c : R) : lineOrd (R := R) (τ c) = Ring.ord R c := by
  rw [lineOrd_equiv]; rfl

/-- The order of `f` is the order of the image of a generator. -/
theorem homOrd_eq_lineOrd (f : L →ₗ[R] L') (t : L) (ht : R ∙ t = ⊤) :
    homOrd f = lineOrd (R := R) (f t) := by
  unfold homOrd lineOrd
  rw [LinearMap.range_eq_map, ← ht, Submodule.map_span, Set.image_singleton]

theorem homOrd_frame (f : L →ₗ[R] L') (τ : R ≃ₗ[R] L) (τ' : R ≃ₗ[R] L') (c : R)
    (hc : f (τ 1) = τ' c) : homOrd f = Ring.ord R c := by
  have ht : R ∙ τ 1 = ⊤ := by
    rw [eq_top_iff]; intro x _
    rw [Submodule.mem_span_singleton]
    exact ⟨τ.symm x, by rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply]⟩
  rw [homOrd_eq_lineOrd f _ ht, hc, lineOrd_frame]

/-- **Orders add under composition** (`g` injective). -/
theorem homOrd_comp (f : L →ₗ[R] L') (g : L' →ₗ[R] L'') (hg : Function.Injective g) :
    homOrd (g ∘ₗ f) = homOrd f + homOrd g :=
  length_coker_comp f g hg

theorem homOrd_equiv (e : L ≃ₗ[R] L') : homOrd (e : L →ₗ[R] L') = 0 := by
  unfold homOrd
  rw [LinearEquiv.range, Module.length_eq_zero_iff, Submodule.Quotient.subsingleton_iff]

end Line


section DVR

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

omit [IsDiscreteValuationRing R] in
theorem ord_mul_of_ne_zero {a b : R} (hb : b ≠ 0) :
    Ring.ord R (a * b) = Ring.ord R a + Ring.ord R b :=
  Ring.ord_mul R (mem_nonZeroDivisors_of_ne_zero hb)

theorem ord_uniformizer {ϖ : R} (hϖ : Irreducible ϖ) : Ring.ord R ϖ = 1 := by
  rw [Ring.ord, ← hϖ.maximalIdeal_eq]
  haveI : IsSimpleModule R (R ⧸ IsLocalRing.maximalIdeal R) :=
    isSimpleModule_iff_isCoatom.mpr (IsLocalRing.maximalIdeal.isMaximal R).out
  exact Module.length_eq_one R _

theorem ord_pow_uniformizer {ϖ : R} (hϖ : Irreducible ϖ) (n : ℕ) :
    Ring.ord R (ϖ ^ n) = n := by
  induction n with
  | zero => simp [Ring.ord_one]
  | succ n ih =>
    rw [pow_succ, ord_mul_of_ne_zero hϖ.ne_zero, ih, ord_uniformizer hϖ]; rfl

/-- **On a DVR, `ord` is the normalized valuation**: `ord_R x = v(x)` for `x ≠ 0`. -/
theorem ord_eq_addVal {x : R} (hx : x ≠ 0) :
    Ring.ord R x = IsDiscreteValuationRing.addVal R x := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hϖ
  rw [mul_comm, ord_mul_of_ne_zero u.ne_zero, ord_isUnit_noether u.isUnit, add_zero,
    ord_pow_uniformizer hϖ, AddValuation.map_mul, AddValuation.map_pow,
    IsDiscreteValuationRing.addVal_uniformizer hϖ,
    IsDiscreteValuationRing.addVal_eq_zero_of_unit, add_zero]
  simp

theorem ord_ne_top_of_ne_zero {c : R} (hc : c ≠ 0) : Ring.ord R c ≠ ⊤ := by
  rw [ord_eq_addVal hc]
  exact fun h => hc ((IsDiscreteValuationRing.addVal_eq_top_iff).mp h)

variable {L L' L'' : Type*} [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R L']
  [AddCommGroup L''] [Module R L'']

/-- **The order of a generic isomorphism** `ϖ^{-n} f` of lines over a DVR, `f : L → L'`
injective: `ord(ϖ^{-n} f) = ℓ(L'/f L) − n ∈ ℤ`. -/
noncomputable def genOrd (f : L →ₗ[R] L') (n : ℕ) : ℤ := ((homOrd f).toNat : ℤ) - n

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem genOrd_frame (f : L →ₗ[R] L') (n : ℕ) (τ : R ≃ₗ[R] L) (τ' : R ≃ₗ[R] L') (c : R)
    (hc : f (τ 1) = τ' c) : genOrd f n = ((Ring.ord R c).toNat : ℤ) - n := by
  rw [genOrd, homOrd_frame f τ τ' c hc]

/-- The order is unchanged by `ϖ^{-n} f = ϖ^{-(n+m)} (ϖ^m f)`. -/
theorem genOrd_smul_pow {ϖ : R} (hϖ : Irreducible ϖ) (f : L →ₗ[R] L') (n m : ℕ)
    (τ : R ≃ₗ[R] L) (τ' : R ≃ₗ[R] L') (c : R) (hc0 : c ≠ 0) (hc : f (τ 1) = τ' c) :
    genOrd (ϖ ^ m • f) (n + m) = genOrd f n := by
  have h' : (ϖ ^ m • f) (τ 1) = τ' (ϖ ^ m * c) := by
    rw [LinearMap.smul_apply, hc, ← smul_eq_mul, map_smul]
  rw [genOrd_frame _ _ τ τ' _ h', genOrd_frame _ _ τ τ' _ hc, ord_mul_of_ne_zero hc0,
    ord_pow_uniformizer hϖ, ENat.toNat_add (by simp) (ord_ne_top_of_ne_zero hc0),
    ENat.toNat_coe]
  push_cast; ring

/-- **Orders of generic isomorphisms add under composition.** -/
theorem genOrd_comp (f : L →ₗ[R] L') (g : L' →ₗ[R] L'') (n m : ℕ) (τ : R ≃ₗ[R] L)
    (τ' : R ≃ₗ[R] L') (τ'' : R ≃ₗ[R] L'') (c d : R) (hc0 : c ≠ 0) (hd0 : d ≠ 0)
    (hc : f (τ 1) = τ' c) (hd : g (τ' 1) = τ'' d) :
    genOrd (g ∘ₗ f) (n + m) = genOrd f n + genOrd g m := by
  have h' : (g ∘ₗ f) (τ 1) = τ'' (c * d) := by
    have : τ' c = c • τ' 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [LinearMap.comp_apply, hc, this, map_smul, hd, ← map_smul, smul_eq_mul]
  rw [genOrd_frame _ _ τ τ'' _ h', genOrd_frame _ _ τ τ' _ hc, genOrd_frame _ _ τ' τ'' _ hd,
    ord_mul_of_ne_zero hd0, ENat.toNat_add (ord_ne_top_of_ne_zero hc0)
      (ord_ne_top_of_ne_zero hd0)]
  push_cast; ring

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- An isomorphism has order `0`. -/
theorem genOrd_equiv (e : L ≃ₗ[R] L') : genOrd (e : L →ₗ[R] L') 0 = 0 := by
  rw [genOrd, homOrd_equiv]; rfl


/-- The tensor frame `1 ↦ τ 1 ⊗ σ 1` of `L ⊗ M`. -/
noncomputable def tensorFrame {M : Type*} [AddCommGroup M] [Module R M] (τ : R ≃ₗ[R] L) (σ : R ≃ₗ[R] M) :
    R ≃ₗ[R] (L ⊗[R] M) :=
  (TensorProduct.lid R R).symm.trans (TensorProduct.congr τ σ)

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem tensorFrame_apply {M : Type*} [AddCommGroup M] [Module R M] (τ : R ≃ₗ[R] L)
    (σ : R ≃ₗ[R] M) (c : R) : tensorFrame τ σ c = c • (τ 1 ⊗ₜ[R] σ 1) := by
  change TensorProduct.congr τ σ ((TensorProduct.lid R R).symm c) = _
  rw [TensorProduct.lid_symm_apply, TensorProduct.congr_tmul, ← TensorProduct.tmul_smul,
    ← map_smul, smul_eq_mul, mul_one]

/-- **Orders of generic isomorphisms add under `⊗`.** -/
theorem genOrd_tensor {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M'] (f : L →ₗ[R] L') (g : M →ₗ[R] M') (n m : ℕ) (τ : R ≃ₗ[R] L)
    (τ' : R ≃ₗ[R] L') (σ : R ≃ₗ[R] M) (σ' : R ≃ₗ[R] M') (c d : R) (hc0 : c ≠ 0) (hd0 : d ≠ 0)
    (hc : f (τ 1) = τ' c) (hd : g (σ 1) = σ' d) :
    genOrd (TensorProduct.map f g) (n + m) = genOrd f n + genOrd g m := by
  have h' : TensorProduct.map f g (tensorFrame τ σ 1) = tensorFrame τ' σ' (c * d) := by
    rw [tensorFrame_apply, tensorFrame_apply, one_smul, TensorProduct.map_tmul, hc, hd]
    have hc' : τ' c = c • τ' 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    have hd' : σ' d = d • σ' 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [hc', hd', TensorProduct.smul_tmul_smul, mul_comm]
  rw [genOrd_frame _ _ _ _ _ h', genOrd_frame _ _ τ τ' _ hc, genOrd_frame _ _ σ σ' _ hd,
    ord_mul_of_ne_zero hd0, ENat.toNat_add (ord_ne_top_of_ne_zero hc0)
      (ord_ne_top_of_ne_zero hd0)]
  push_cast; ring

end DVR

end ArithCoh.Deligne.Noether
