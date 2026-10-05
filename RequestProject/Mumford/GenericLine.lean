module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Module.Lattice
public import RequestProject.Mumford.RootDescent

/-!
# Generic arithmetic lines: invertible lattices in a `K`-line

Part II of the generic-section route (`docs/MUM_GENERIC_SECTION_DESCENT_2026-10-04.md`, sections 1
and 7). Here `R` is a Dedekind domain (`𝓞_K` in the application), `K` its fraction field, and `V` a
`K`-vector space with a compatible `R`-module structure. A line on `S = Spec R` is modelled by its
generic fibre `V`, a `K`-line, together with the invertible `R`-lattice `L ⊆ V`. A rational section
is a nonzero vector `s ∈ V`.

* `lineSpan I s = I · s` for `I ⊆ K`, and `coeffSubmodule K L s = {a ∈ K | a • s ∈ L}`.
* `IsLineLattice K L`: `L = J · s` for a nonzero fractional ideal `J` and some `s ≠ 0`.
  `isLineLattice_of_isLattice` shows that every Mathlib lattice (`Submodule.IsLattice`) in a
  `K`-line is one. In a `K`-line, a line lattice is `J · s` along **every** nonzero `s`
  (`IsLineLattice.exists_eq_lineSpan`).
* Operations:
  - tensor powers: `powLattice K L n ⊆ ⨂[K]^n V`, with `(J · s)^{⊗n} = J^n · s^{⊗n}`
    (`powLattice_lineSpan`);
  - binary tensor products: `tensorLattice K L₁ L₂ ⊆ V₁ ⊗[K] V₂`, with
    `(I · s) ⊗ (J · t) = IJ · (s ⊗ t)`;
  - duals: `dualLattice K L ⊆ V^∨`, with `(J · s)^∨ = J⁻¹ · s^∨`;
  - transport along a `K`-linear isomorphism (`IsLineLattice.map`).
* Orders: `sectionOrd K v L s = -ord_v(coeffIdeal K L s)`, the order of vanishing at `v` of the
  rational section `s` of `L`. It is additive for `⊗`, negated by duals, multiplied by `n` by
  `n`-th tensor powers, and `s` generates `L` iff all its orders vanish
  (`eq_span_iff_forall_sectionOrd_eq_zero`).
* `divisorLine K d = O_S(Σ d_v [v]) ⊆ K`, whose canonical section `1` has order `d_v` at `v`.
* **Root descent for lines.**
  - `tensorPower_generator_descends`: if `s^{⊗N}` generates `L^{⊗N}`, then `s` generates `L`. The
    proof is the order argument `N · ord_v(s) = 0 ⇒ ord_v(s) = 0`.
  - `rationalSection_integral_of_tensorPower_integral`: the same, up to a unit of `R`.
  - `powLattice_injective`: line lattices with equal `N`-th tensor powers are equal.
* `latticeEquivOfGenerator`: a generator gives the actual `R`-linear isomorphism `L ≃ R`.

No class-number hypothesis appears anywhere. A Picard class is never used; the objects are the
lattices themselves.
-/

@[expose] public section

open IsDedekindDomain FractionalIdeal nonZeroDivisors Module
open scoped Pointwise TensorProduct

namespace ArithCoh.Mumford

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K]
variable {V : Type*} [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]

/-! ### Lattices along a vector -/

variable (K) in
/-- The coefficients of `s` landing in `L`: `{a ∈ K | a • s ∈ L}`. -/
def coeffSubmodule (L : Submodule R V) (s : V) : Submodule R K :=
  L.comap ((LinearMap.toSpanSingleton K V s).restrictScalars R)

@[simp] lemma mem_coeffSubmodule {L : Submodule R V} {s : V} {a : K} :
    a ∈ coeffSubmodule K L s ↔ a • s ∈ L := Iff.rfl

/-- The lattice `I · s` along a vector `s`, for an `R`-submodule `I ⊆ K`. -/
def lineSpan (I : Submodule R K) (s : V) : Submodule R V :=
  I.map ((LinearMap.toSpanSingleton K V s).restrictScalars R)

lemma mem_lineSpan {I : Submodule R K} {s x : V} :
    x ∈ lineSpan I s ↔ ∃ a ∈ I, a • s = x := by
  simp [lineSpan]

/-- The coefficients of `I · s` along `s` itself are `I`. -/
lemma coeffSubmodule_lineSpan_self {I : Submodule R K} {s : V} (hs : s ≠ 0) :
    coeffSubmodule K (lineSpan I s) s = I := by
  ext a
  rw [mem_coeffSubmodule, mem_lineSpan]
  constructor
  · rintro ⟨b, hb, hab⟩
    rwa [smul_left_injective K hs hab] at hb
  · intro ha
    exact ⟨a, ha, rfl⟩

lemma eq_of_lineSpan_eq {I J : Submodule R K} {s : V} (hs : s ≠ 0)
    (h : lineSpan I s = lineSpan J s) : I = J := by
  rw [← coeffSubmodule_lineSpan_self (I := I) hs, h, coeffSubmodule_lineSpan_self hs]

/-- The span of one vector is the unit coefficient lattice along it. -/
lemma lineSpan_one (s : V) : lineSpan (1 : Submodule R K) s = R ∙ s := by
  rw [lineSpan, Submodule.one_eq_span, Submodule.map_span]
  simp

/-- Changing the vector by a scalar multiplies the coefficients. -/
lemma lineSpan_smul (I : Submodule R K) (c : K) (s : V) :
    lineSpan I (c • s) = lineSpan (I * Submodule.span R {c}) s := by
  ext x
  simp only [mem_lineSpan, Submodule.mem_mul_span_singleton]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a * c, ⟨a, ha, rfl⟩, by rw [mul_smul]⟩
  · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, by rw [mul_smul]⟩

/-- A `K`-linear map carries `I · s` to `I · f(s)`. -/
lemma lineSpan_map {W : Type*} [AddCommGroup W] [Module K W] [Module R W] [IsScalarTower R K W]
    (f : V →ₗ[K] W) (I : Submodule R K) (s : V) :
    (lineSpan I s).map (f.restrictScalars R) = lineSpan I (f s) := by
  ext x
  simp only [Submodule.mem_map, mem_lineSpan, LinearMap.coe_restrictScalars]
  constructor
  · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, (f.map_smul a s).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a • s, ⟨a, ha, rfl⟩, f.map_smul a s⟩

/-! ### Tensor powers -/

variable (K) in
/-- The `n`-th tensor power of the lattice `L`: the `R`-span of the pure tensors of elements of
`L` in `⨂[K]^n V`. -/
def powLattice (L : Submodule R V) (n : ℕ) : Submodule R (⨂[K] (_ : Fin n), V) :=
  Submodule.span R {x | ∃ f : Fin n → V, (∀ i, f i ∈ L) ∧ PiTensorProduct.tprod K f = x}

/-- **`(J · s)^{⊗n} = J^n · s^{⊗n}`.** -/
theorem powLattice_lineSpan (I : Submodule R K) (s : V) (n : ℕ) :
    powLattice K (lineSpan I s) n =
      lineSpan (I ^ n) (PiTensorProduct.tprod K (fun _ : Fin n => s)) := by
  have hset : {x | ∃ f : Fin n → V, (∀ i, f i ∈ lineSpan I s) ∧ PiTensorProduct.tprod K f = x} =
      (fun c : K => c • PiTensorProduct.tprod K (fun _ : Fin n => s)) '' ((I : Set K) ^ n) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨f, hf, rfl⟩
      choose a ha hfa using fun i => mem_lineSpan.mp (hf i)
      refine ⟨∏ i, a i, Set.mem_pow_iff_prod.mpr ⟨a, ha, rfl⟩, ?_⟩
      rw [← MultilinearMap.map_smul_univ]
      exact congrArg _ (funext hfa)
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨a, ha, rfl⟩ := Set.mem_pow_iff_prod.mp hc
      exact ⟨fun i => a i • s, fun i => mem_lineSpan.mpr ⟨a i, ha i, rfl⟩,
        MultilinearMap.map_smul_univ _ a _⟩
  rw [powLattice, hset, lineSpan, Submodule.pow_eq_span_pow_set, Submodule.map_span]
  rfl

/-- Tensor powers of lattices commute with transport along a `K`-linear map. -/
theorem powLattice_map {W : Type*} [AddCommGroup W] [Module K W] [Module R W]
    [IsScalarTower R K W] (f : V →ₗ[K] W) (L : Submodule R V) (n : ℕ) :
    (powLattice K L n).map ((PiTensorProduct.map fun _ => f).restrictScalars R) =
      powLattice K (L.map (f.restrictScalars R)) n := by
  rw [powLattice, powLattice, Submodule.map_span]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_setOf_eq, LinearMap.coe_restrictScalars]
  constructor
  · rintro ⟨y, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨fun i => f (g i), fun i => ⟨g i, hg i, rfl⟩, (PiTensorProduct.map_tprod _ _).symm⟩
  · rintro ⟨h, hh, rfl⟩
    choose g hg hgh using fun i => (hh i)
    refine ⟨PiTensorProduct.tprod K g, ⟨g, hg, rfl⟩, ?_⟩
    rw [PiTensorProduct.map_tprod]
    exact congrArg _ (funext hgh)

/-- `s^{⊗n} ≠ 0` for `s ≠ 0`: a functional with `φ s = 1` gives `φ^{⊗n}(s^{⊗n}) = 1`. -/
lemma tprod_const_ne_zero {s : V} (hs : s ≠ 0) (n : ℕ) :
    PiTensorProduct.tprod K (fun _ : Fin n => s) ≠ 0 := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hs
  intro h
  have := congrArg (PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra K (Fin n) K).compLinearMap fun _ => φ)) h
  simp [hφ] at this

/-! ### Binary tensor products -/

section Tensor

variable {W : Type*} [AddCommGroup W] [Module K W] [Module R W] [IsScalarTower R K W]

variable (K) in
/-- The tensor product of lattices: the `R`-span of `a ⊗ b` with `a ∈ L₁`, `b ∈ L₂`. -/
def tensorLattice (L₁ : Submodule R V) (L₂ : Submodule R W) : Submodule R (V ⊗[K] W) :=
  Submodule.span R {x | ∃ a ∈ L₁, ∃ b ∈ L₂, a ⊗ₜ[K] b = x}

/-- **`(I · s) ⊗ (J · t) = IJ · (s ⊗ t)`.** -/
theorem tensorLattice_lineSpan (I J : Submodule R K) (s : V) (t : W) :
    tensorLattice K (lineSpan I s) (lineSpan J t) = lineSpan (I * J) (s ⊗ₜ[K] t) := by
  have hset : {x | ∃ a ∈ lineSpan I s, ∃ b ∈ lineSpan J t, a ⊗ₜ[K] b = x} =
      (fun c : K => c • (s ⊗ₜ[K] t)) '' ((I : Set K) * (J : Set K)) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_mul, mem_lineSpan, SetLike.mem_coe]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, (TensorProduct.smul_tmul_smul a b s t).symm⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨a • s, ⟨a, ha, rfl⟩, b • t, ⟨b, hb, rfl⟩, TensorProduct.smul_tmul_smul a b s t⟩
  rw [tensorLattice, hset, lineSpan, Submodule.mul_eq_span_mul_set, Submodule.map_span]
  rfl

/-- `s ⊗ t ≠ 0` for `s, t ≠ 0` over a field. -/
lemma tmul_ne_zero_of_ne_zero {s : V} (hs : s ≠ 0) {t : W} (ht : t ≠ 0) : s ⊗ₜ[K] t ≠ 0 := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hs
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one K ht
  intro h
  have := congrArg (TensorProduct.lift ((LinearMap.mul K K).compl₁₂ φ ψ)) h
  simp [hφ, hψ] at this

end Tensor

/-! ### Duals -/

variable (K) in
/-- The dual lattice `{φ ∈ V^∨ | φ(L) ⊆ R}`. -/
def dualLattice (L : Submodule R V) : Submodule R (Module.Dual K V) where
  carrier := {φ | ∀ x ∈ L, φ x ∈ (1 : Submodule R K)}
  zero_mem' := fun x _ => by simp
  add_mem' := fun hφ hψ x hx => by
    simpa using Submodule.add_mem _ (hφ x hx) (hψ x hx)
  smul_mem' := fun r φ hφ x hx => by
    simpa using Submodule.smul_mem _ r (hφ x hx)

omit [IsScalarTower R K V] in
lemma mem_dualLattice {L : Submodule R V} {φ : Module.Dual K V} :
    φ ∈ dualLattice K L ↔ ∀ x ∈ L, φ x ∈ (1 : Submodule R K) := Iff.rfl

/-! ### Line lattices -/

variable (K) in
/-- **An invertible lattice in a `K`-line**: `L = J · s` with `J` a nonzero fractional ideal and
`s ≠ 0`. -/
def IsLineLattice (L : Submodule R V) : Prop :=
  ∃ (J : FractionalIdeal R⁰ K) (s : V), J ≠ 0 ∧ s ≠ 0 ∧ L = lineSpan (J : Submodule R K) s

lemma isLineLattice_lineSpan {J : FractionalIdeal R⁰ K} (hJ : J ≠ 0) {s : V} (hs : s ≠ 0) :
    IsLineLattice K (lineSpan (J : Submodule R K) s) :=
  ⟨J, s, hJ, hs, rfl⟩

lemma isLineLattice_span_singleton {s : V} (hs : s ≠ 0) : IsLineLattice K (R ∙ s) :=
  ⟨1, s, one_ne_zero, hs, by rw [coe_one, lineSpan_one]⟩

/-- Line lattices are transported by `K`-linear isomorphisms. -/
lemma IsLineLattice.map {W : Type*} [AddCommGroup W] [Module K W] [Module R W]
    [IsScalarTower R K W] {L : Submodule R V} (hL : IsLineLattice K L) (f : V ≃ₗ[K] W) :
    IsLineLattice K (L.map ((f : V →ₗ[K] W).restrictScalars R)) := by
  obtain ⟨J, s, hJ, hs, rfl⟩ := hL
  exact ⟨J, f s, hJ, by simpa using hs, by rw [lineSpan_map]; rfl⟩

/-- **Bridge to Mathlib's lattices.** A finitely generated `R`-submodule spanning a `K`-line is a
line lattice. -/
lemma isLineLattice_of_isLattice [IsFractionRing R K] (hV : finrank K V = 1) (L : Submodule R V)
    [hL : L.IsLattice K] : IsLineLattice K L := by
  have hV' : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  obtain ⟨s, hs⟩ := exists_ne (0 : V)
  have hall : ∀ w : V, ∃ c : K, c • s = w := (finrank_eq_one_iff_of_nonzero' s hs).mp hV
  obtain ⟨e, he⟩ : ∃ e : K ≃ₗ[K] V, ∀ a, e a = a • s :=
    ⟨LinearEquiv.ofBijective (LinearMap.toSpanSingleton K V s)
      ⟨fun a b hab => smul_left_injective K hs hab, fun w => hall w⟩, fun a => rfl⟩
  have hcoeff : coeffSubmodule K L s = L.map ((e.symm : V →ₗ[K] K).restrictScalars R) := by
    ext a
    simp only [mem_coeffSubmodule, Submodule.mem_map, LinearMap.coe_restrictScalars,
      LinearEquiv.coe_coe]
    constructor
    · intro ha
      refine ⟨a • s, ha, ?_⟩
      rw [← he, e.symm_apply_apply]
    · rintro ⟨w, hw, rfl⟩
      rwa [← he, e.apply_symm_apply]
  have hfg : (coeffSubmodule K L s).FG := hcoeff ▸ hL.fg.map _
  let J : FractionalIdeal R⁰ K := ⟨coeffSubmodule K L s, isFractional_of_fg hfg⟩
  have hJL : L = lineSpan (J : Submodule R K) s := by
    ext w
    obtain ⟨c, rfl⟩ := hall w
    rw [mem_lineSpan]
    constructor
    · intro hw
      exact ⟨c, hw, rfl⟩
    · rintro ⟨a, ha, hac⟩
      rw [← smul_left_injective K hs hac]
      exact ha
  refine ⟨J, s, ?_, hs, hJL⟩
  intro hJ
  have h0 : L = ⊥ := by
    rw [hJL, hJ, coe_zero, eq_bot_iff]
    intro w hw
    obtain ⟨a, ha, rfl⟩ := mem_lineSpan.mp hw
    rw [Submodule.mem_bot] at ha ⊢
    rw [ha, zero_smul]
  have := hL.span_eq_top
  rw [h0, Submodule.bot_coe, Submodule.span_zero_singleton] at this
  exact bot_ne_top this

/-! ### Orders of rational sections -/

section Order

variable [IsDedekindDomain R] [IsFractionRing R K]

variable (K) in
/-- The coefficient fractional ideal `{a ∈ K | a • s ∈ L}` of `L` along `s` (`0` if this is not
fractional). -/
noncomputable def coeffIdeal (L : Submodule R V) (s : V) : FractionalIdeal R⁰ K := by
  classical
  exact if h : IsFractional R⁰ (coeffSubmodule K L s) then ⟨coeffSubmodule K L s, h⟩ else 0

omit [IsDedekindDomain R] [IsFractionRing R K] in
lemma coeffIdeal_lineSpan (J : FractionalIdeal R⁰ K) {s : V} (hs : s ≠ 0) :
    coeffIdeal K (lineSpan (J : Submodule R K) s) s = J := by
  have h := coeffSubmodule_lineSpan_self (I := (J : Submodule R K)) hs
  have hf : IsFractional R⁰ (coeffSubmodule K (lineSpan (J : Submodule R K) s) s) := by
    rw [h]
    exact J.isFractional
  unfold coeffIdeal
  rw [dif_pos hf]
  exact coeToSubmodule_injective h

variable (K) in
/-- **The order at `v` of the rational section `s` of `L`.** If `L = J · s`, then near `v` a
generator of `L` is `ϖ^{ord_v J} s`, so `s` vanishes to order `-ord_v(J)`. -/
noncomputable def sectionOrd (v : HeightOneSpectrum R) (L : Submodule R V) (s : V) : ℤ :=
  -count K v (coeffIdeal K L s)

lemma sectionOrd_lineSpan (v : HeightOneSpectrum R) (J : FractionalIdeal R⁰ K) {s : V}
    (hs : s ≠ 0) : sectionOrd K v (lineSpan (J : Submodule R K) s) s = -count K v J := by
  rw [sectionOrd, coeffIdeal_lineSpan J hs]

/-- A generator has order zero everywhere. -/
lemma sectionOrd_span_singleton (v : HeightOneSpectrum R) {s : V} (hs : s ≠ 0) :
    sectionOrd K v (R ∙ s) s = 0 := by
  rw [← lineSpan_one (K := K), ← coe_one (S := R⁰) (P := K), sectionOrd_lineSpan v 1 hs,
    count_one, neg_zero]

/-- **Orders multiply under tensor powers**: `ord_v(s^{⊗n}) = n · ord_v(s)`. -/
lemma sectionOrd_powLattice (v : HeightOneSpectrum R) (J : FractionalIdeal R⁰ K) {s : V}
    (hs : s ≠ 0) (n : ℕ) :
    sectionOrd K v (powLattice K (lineSpan (J : Submodule R K) s) n)
        (PiTensorProduct.tprod K fun _ : Fin n => s) =
      n * sectionOrd K v (lineSpan (J : Submodule R K) s) s := by
  rw [powLattice_lineSpan, ← coe_pow, sectionOrd_lineSpan v _ (tprod_const_ne_zero hs n),
    sectionOrd_lineSpan v J hs, count_pow]
  ring

/-- **Orders add under tensor products**: `ord_v(s ⊗ t) = ord_v(s) + ord_v(t)`. -/
lemma sectionOrd_tensorLattice {W : Type*} [AddCommGroup W] [Module K W] [Module R W]
    [IsScalarTower R K W] (v : HeightOneSpectrum R) {I J : FractionalIdeal R⁰ K} (hI : I ≠ 0)
    (hJ : J ≠ 0) {s : V} (hs : s ≠ 0) {t : W} (ht : t ≠ 0) :
    sectionOrd K v (tensorLattice K (lineSpan (I : Submodule R K) s)
        (lineSpan (J : Submodule R K) t)) (s ⊗ₜ[K] t) =
      sectionOrd K v (lineSpan (I : Submodule R K) s) s +
        sectionOrd K v (lineSpan (J : Submodule R K) t) t := by
  rw [tensorLattice_lineSpan, ← coe_mul, sectionOrd_lineSpan v _ (tmul_ne_zero_of_ne_zero hs ht),
    sectionOrd_lineSpan v I hs, sectionOrd_lineSpan v J ht, count_mul K v hI hJ]
  ring

/-- In a `K`-line, a line lattice is a nonzero fractional multiple of any nonzero vector. -/
lemma IsLineLattice.exists_eq_lineSpan (hV : finrank K V = 1) {L : Submodule R V}
    (hL : IsLineLattice K L) {s : V} (hs : s ≠ 0) :
    ∃ J : FractionalIdeal R⁰ K, J ≠ 0 ∧ L = lineSpan (J : Submodule R K) s := by
  obtain ⟨J, t, hJ, ht, rfl⟩ := hL
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' s hs).mp hV t
  have hc : c ≠ 0 := by
    rintro rfl
    exact ht (zero_smul K s)
  refine ⟨J * spanSingleton R⁰ c, mul_ne_zero hJ (spanSingleton_ne_zero_iff.mpr hc), ?_⟩
  rw [lineSpan_smul, coe_mul, coe_spanSingleton]

lemma IsLineLattice.powLattice {L : Submodule R V} (hL : IsLineLattice K L) (n : ℕ) :
    IsLineLattice K (powLattice K L n) := by
  obtain ⟨J, s, hJ, hs, rfl⟩ := hL
  exact ⟨J ^ n, _, pow_ne_zero n hJ, tprod_const_ne_zero hs n,
    by rw [powLattice_lineSpan, coe_pow]⟩

lemma IsLineLattice.tensorLattice {W : Type*} [AddCommGroup W] [Module K W] [Module R W]
    [IsScalarTower R K W] {L₁ : Submodule R V} {L₂ : Submodule R W} (h₁ : IsLineLattice K L₁)
    (h₂ : IsLineLattice K L₂) : IsLineLattice K (tensorLattice K L₁ L₂) := by
  obtain ⟨I, s, hI, hs, rfl⟩ := h₁
  obtain ⟨J, t, hJ, ht, rfl⟩ := h₂
  exact ⟨I * J, s ⊗ₜ[K] t, mul_ne_zero hI hJ, tmul_ne_zero_of_ne_zero hs ht,
    by rw [tensorLattice_lineSpan, coe_mul]⟩

/-- **`(J · s)^∨ = J⁻¹ · s^∨`** in a `K`-line, where `s^∨(s) = 1`. -/
theorem dualLattice_lineSpan (hV : finrank K V = 1) {J : FractionalIdeal R⁰ K} (hJ : J ≠ 0)
    {s : V} {φ : Module.Dual K V} (hφ : φ s = 1) :
    dualLattice K (lineSpan (J : Submodule R K) s) =
      lineSpan ((J⁻¹ : FractionalIdeal R⁰ K) : Submodule R K) φ := by
  have hs : s ≠ 0 := by
    rintro rfl
    simp at hφ
  have hall := (finrank_eq_one_iff_of_nonzero' s hs).mp hV
  have hψ : ∀ ψ : Module.Dual K V, ψ s • φ = ψ := by
    intro ψ
    ext x
    obtain ⟨c, rfl⟩ := hall x
    simp [hφ, mul_comm]
  have hone : ∀ x : K, x ∈ (1 : FractionalIdeal R⁰ K) ↔ x ∈ (1 : Submodule R K) := by
    intro x
    rw [← mem_coe, coe_one]
  ext ψ
  rw [mem_dualLattice, mem_lineSpan]
  constructor
  · intro h
    refine ⟨ψ s, ?_, hψ ψ⟩
    rw [mem_coe, mem_inv_iff hJ]
    intro y hy
    have := h (y • s) (mem_lineSpan.mpr ⟨y, hy, rfl⟩)
    rw [map_smul, smul_eq_mul, mul_comm] at this
    exact (hone _).mpr this
  · rintro ⟨a, ha, rfl⟩ x hx
    obtain ⟨y, hy, rfl⟩ := mem_lineSpan.mp hx
    rw [mem_coe, mem_inv_iff hJ] at ha
    simpa [hφ, mul_comm] using (hone _).mp (ha y hy)

lemma IsLineLattice.dualLattice (hV : finrank K V = 1) {L : Submodule R V}
    (hL : IsLineLattice K L) : IsLineLattice K (dualLattice K L) := by
  obtain ⟨J, s, hJ, hs, rfl⟩ := hL
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hs
  refine ⟨J⁻¹, φ, inv_ne_zero hJ, ?_, dualLattice_lineSpan hV hJ hφ⟩
  rintro rfl
  simp at hφ

/-- **Orders are negated by duals**: `ord_v(s^∨) = -ord_v(s)`. -/
lemma sectionOrd_dualLattice (hV : finrank K V = 1) (v : HeightOneSpectrum R)
    {J : FractionalIdeal R⁰ K} (hJ : J ≠ 0) {s : V} {φ : Module.Dual K V} (hφ : φ s = 1) :
    sectionOrd K v (dualLattice K (lineSpan (J : Submodule R K) s)) φ =
      -sectionOrd K v (lineSpan (J : Submodule R K) s) s := by
  have hs : s ≠ 0 := by
    rintro rfl
    simp at hφ
  have hφ0 : φ ≠ 0 := by
    rintro rfl
    simp at hφ
  rw [dualLattice_lineSpan hV hJ hφ, sectionOrd_lineSpan v _ hφ0, sectionOrd_lineSpan v J hs,
    count_inv]

/-- **A rational section generates a line lattice iff all its orders vanish.** -/
theorem eq_span_iff_forall_sectionOrd_eq_zero (hV : finrank K V = 1) {L : Submodule R V}
    (hL : IsLineLattice K L) {s : V} (hs : s ≠ 0) :
    L = R ∙ s ↔ ∀ v : HeightOneSpectrum R, sectionOrd K v L s = 0 := by
  obtain ⟨J, hJ, rfl⟩ := hL.exists_eq_lineSpan hV hs
  constructor
  · intro h v
    rw [h]
    exact sectionOrd_span_singleton v hs
  · intro h
    have hJ1 : J = 1 := fractionalIdeal_eq_one_of_count_eq_zero hJ fun v => by
      have := h v
      rw [sectionOrd_lineSpan v J hs, neg_eq_zero] at this
      exact this
    rw [hJ1, coe_one, lineSpan_one]

/-! ### Divisor lines -/

variable (K) in
/-- The fractional ideal `∏_v v^{d_v}` of a finitely supported divisor on `Spec R`. -/
noncomputable def divisorIdeal (d : HeightOneSpectrum R →₀ ℤ) : FractionalIdeal R⁰ K :=
  d.prod fun v e => (v.asIdeal : FractionalIdeal R⁰ K) ^ e

lemma count_divisorIdeal (v : HeightOneSpectrum R) (d : HeightOneSpectrum R →₀ ℤ) :
    count K v (divisorIdeal K d) = d v :=
  count_finsuppProd K v d

lemma divisorIdeal_ne_zero (d : HeightOneSpectrum R →₀ ℤ) : divisorIdeal K d ≠ 0 := by
  rw [divisorIdeal, Finsupp.prod]
  exact Finset.prod_ne_zero_iff.mpr fun v _ =>
    zpow_ne_zero _ (coeIdeal_ne_zero.mpr v.ne_bot)

variable (K) in
/-- **The line `O_S(D)` of a divisor `D = Σ d_v [v]`**: the rational functions `f` with
`div f + D ≥ 0`, i.e. `∏_v v^{-d_v} ⊆ K`. -/
noncomputable def divisorLine (d : HeightOneSpectrum R →₀ ℤ) : Submodule R K :=
  lineSpan ((divisorIdeal K (-d) : FractionalIdeal R⁰ K) : Submodule R K) (1 : K)

lemma isLineLattice_divisorLine (d : HeightOneSpectrum R →₀ ℤ) :
    IsLineLattice K (divisorLine K d) :=
  isLineLattice_lineSpan (divisorIdeal_ne_zero (-d)) one_ne_zero

/-- **The canonical section `1_D` of `O_S(D)` vanishes to order `d_v` at `v`.** -/
lemma sectionOrd_divisorLine (v : HeightOneSpectrum R) (d : HeightOneSpectrum R →₀ ℤ) :
    sectionOrd K v (divisorLine K d) (1 : K) = d v := by
  rw [divisorLine, sectionOrd_lineSpan v _ one_ne_zero, count_divisorIdeal, Finsupp.neg_apply,
    neg_neg]

end Order

/-! ### Root descent for lines -/

section Descent

variable [IsDedekindDomain R] [IsFractionRing R K]

/-- **Line lattices with equal `N`-th tensor powers are equal** (`N ≠ 0`). -/
theorem powLattice_injective (hV : finrank K V = 1) {L L' : Submodule R V}
    (hL : IsLineLattice K L) (hL' : IsLineLattice K L') {N : ℕ} (hN : N ≠ 0)
    (h : powLattice K L N = powLattice K L' N) : L = L' := by
  obtain ⟨J', s, hJ', hs, rfl⟩ := hL'
  obtain ⟨J, -, rfl⟩ := hL.exists_eq_lineSpan hV hs
  rw [powLattice_lineSpan, powLattice_lineSpan] at h
  have h1 : J ^ N = J' ^ N := by
    have : ((J ^ N : FractionalIdeal R⁰ K) : Submodule R K) =
        ((J' ^ N : FractionalIdeal R⁰ K) : Submodule R K) := by
      rw [coe_pow, coe_pow]
      exact eq_of_lineSpan_eq (tprod_const_ne_zero hs N) h
    exact coeToSubmodule_injective this
  rw [eq_of_pow_eq_pow hN hJ' h1]

/-- **The `N`-th power of a rational section generates the `N`-th power lattice only if every
order of the section vanishes**: `N · ord_v(s) = ord_v(s^{⊗N}) = 0`. -/
theorem sectionOrd_eq_zero_of_tensorPower (hV : finrank K V = 1) {L : Submodule R V}
    (hL : IsLineLattice K L) {s : V} (hs : s ≠ 0) {N : ℕ} (hN : N ≠ 0)
    (h : powLattice K L N = R ∙ PiTensorProduct.tprod K (fun _ : Fin N => s))
    (v : HeightOneSpectrum R) : sectionOrd K v L s = 0 := by
  obtain ⟨J, -, rfl⟩ := hL.exists_eq_lineSpan hV hs
  have hpow := sectionOrd_powLattice v J hs N
  rw [h, sectionOrd_span_singleton v (tprod_const_ne_zero hs N)] at hpow
  exact (mul_eq_zero.mp hpow.symm).resolve_left (by exact_mod_cast hN)

/-- **Root descent for a rational section** (`tensorPower_generator_descends`). If `s ∈ V ∖ 0` and
`s^{⊗N}` generates `L^{⊗N}` with `N ≠ 0`, then `s` generates `L`. No class-number hypothesis and no
choice of `N`-th root is involved: the section `s` is given. -/
theorem tensorPower_generator_descends (hV : finrank K V = 1) {L : Submodule R V}
    (hL : IsLineLattice K L) {s : V} (hs : s ≠ 0) {N : ℕ} (hN : N ≠ 0)
    (h : powLattice K L N = R ∙ PiTensorProduct.tprod K (fun _ : Fin N => s)) :
    L = R ∙ s :=
  (eq_span_iff_forall_sectionOrd_eq_zero hV hL hs).mpr
    (sectionOrd_eq_zero_of_tensorPower hV hL hs hN h)

/-- **Root descent up to a unit**: if `u · s^{⊗N}` generates `L^{⊗N}` for a unit `u` of `R`, then
`s` generates `L`. -/
theorem rationalSection_integral_of_tensorPower_integral (hV : finrank K V = 1)
    {L : Submodule R V} (hL : IsLineLattice K L) {s : V} (hs : s ≠ 0) {N : ℕ} (hN : N ≠ 0)
    (u : Rˣ)
    (h : powLattice K L N = R ∙ ((u : R) • PiTensorProduct.tprod K (fun _ : Fin N => s))) :
    L = R ∙ s := by
  rw [Submodule.span_singleton_smul_eq u.isUnit] at h
  exact tensorPower_generator_descends hV hL hs hN h

variable (K) in
/-- **The actual isomorphism.** A generator `s` of `L` gives the `R`-linear isomorphism `L ≃ R`,
`s ↦ 1`. -/
noncomputable def latticeEquivOfGenerator {L : Submodule R V} {s : V} (h : L = R ∙ s)
    (hs : s ≠ 0) : L ≃ₗ[R] R :=
  haveI : Module.IsTorsionFree R V := .trans_faithfulSMul R K V
  (LinearEquiv.ofEq L (R ∙ s) h).trans (LinearEquiv.coord R V s hs)

lemma latticeEquivOfGenerator_self {L : Submodule R V} {s : V} (h : L = R ∙ s) (hs : s ≠ 0) :
    latticeEquivOfGenerator K h hs ⟨s, h ▸ Submodule.mem_span_singleton_self s⟩ = 1 := by
  haveI : Module.IsTorsionFree R V := .trans_faithfulSMul R K V
  exact LinearEquiv.coord_self R V s hs

end Descent

end ArithCoh.Mumford
