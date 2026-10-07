module

public import RequestProject.Mumford.GenericLine
public import RequestProject.DRR.Lattice

/-!
# Generic-section descent for the Mumford isomorphism

Parts V–VII of the generic-section route (`docs/MUM_GENERIC_SECTION_DESCENT_2026-10-04.md`,
sections 6–8). Everything here is proved from explicit hypotheses. No Mumford isomorphism is
assumed, and no external theorem appears as an axiom.

Let `L₁ ⊆ V₁` and `L₂ ⊆ V₂` be invertible lattices in `K`-lines. In the application:
* `L₁ = λ_π(𝒪_X)^{⊗12}`;
* `L₂ = ⟨ω, ω⟩ ⊗ 𝒪(Δ)`;
* `μ : V₁ ≃ V₂` is the generic smooth Mumford isomorphism `μ_K`;
* `Φ_N = u · μ^{⊗N}` is an integral isomorphism `L₁^{⊗N} ≃ L₂^{⊗N}`.

Results:

* `map_scaledTensorPower_lineSpan`: `(c μ^{⊗N})(I^N · s^{⊗N}) = (c) I^N · μ(s)^{⊗N}`.
* **`integral_iff_spanSingleton_eq_one`** (Part V, the scalar). If `c μ^{⊗N}` maps `L₁^{⊗N}`
  onto `L₂^{⊗N}`, then `μ(L₁) = L₂` **iff `c` is a unit of `R`**. A stray factor such as a prime
  `p` changes the conclusion, so the universal scalar must be known to be a unit.
* **`mumford_generic_section_descent`** (Part VI). If `u μ^{⊗N}` maps `L₁^{⊗N}` onto `L₂^{⊗N}`
  for a unit `u` (for example `u = ±1`), then `μ(L₁) = L₂`.
* `mumfordLatticeEquiv`: the resulting actual `R`-linear isomorphism `L₁ ≃ L₂`, which is `μ` on
  elements.
* `mumfordSection_generates`, `mumfordTrivialization`: the same in the form
  `M_X = λ^{12} ⊗ ⟨ω,ω⟩^{-1} ⊗ 𝒪(-Δ) ≃ 𝒪_S`. If `Φ_N` generates `M_X^{⊗N}` and restricts to
  `u μ_K^{⊗N}`, then `μ_K` generates `M_X`.
* `sectionOrd_mumford_correction` (Part VII). For `M' = J · μ` (the line `λ^{12} ⊗ ⟨ω,ω⟩^{-1}`),
  `ord_v(μ ⊗ 1_Δ^∨) = ord_v(μ) - δ_v` in `M' ⊗ 𝒪(Δ)^∨`. Hence `μ` has order `δ_v` before the
  `𝒪(-Δ)` correction exactly when the corrected section has order `0`
  (`sectionOrd_mumford_correction_eq_zero_iff`).
* `discriminant_node_order`: nodes of thickness `e_z` and residue degree `f_z` over `v` give the
  canonical section of `𝒪(Δ)` order `Σ e_z f_z` at `v`. The lengths themselves are
  `semistable_defect_length` and `nodeDefect_length_dvr`.
* `isLineLattice_detIdeal`: the determinant ideal `detIdeal b Λ` of the existing determinant layer
  is the coefficient ideal of a line lattice. This is how the class-level determinant layer sits
  inside the line-level model.
-/

@[expose] public section

open IsDedekindDomain FractionalIdeal nonZeroDivisors Module
open scoped TensorProduct

namespace ArithCoh.Mumford

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

section Descent

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [Module R V₁] [IsScalarTower R K V₁]
  [AddCommGroup V₂] [Module K V₂] [Module R V₂] [IsScalarTower R K V₂]

omit [IsDedekindDomain R] [IsFractionRing R K] [Module R V₂] [IsScalarTower R K V₂] in
/-- `(c μ^{⊗N})(I^N · s^{⊗N}) = ((c) I^N) · μ(s)^{⊗N}`. -/
theorem map_scaledTensorPower_lineSpan (c : K) (μ : V₁ →ₗ[K] V₂) (I : Submodule R K) (s : V₁)
    (N : ℕ) :
    (powLattice K (lineSpan I s) N).map
        ((c • PiTensorProduct.map fun _ : Fin N => μ).restrictScalars R) =
      lineSpan (I ^ N * Submodule.span R {c}) (PiTensorProduct.tprod K fun _ : Fin N => μ s) := by
  rw [powLattice_lineSpan, lineSpan_map, LinearMap.smul_apply, PiTensorProduct.map_tprod,
    lineSpan_smul]

/-- **The universal scalar must be a unit (Part V).** Suppose `c μ^{⊗N}` maps `L₁^{⊗N}` onto
`L₂^{⊗N}` with `N ≠ 0`. Then `μ(L₁) = L₂` iff `(c) = (1)`, that is iff `c` is a unit of `R`. -/
theorem integral_iff_spanSingleton_eq_one (hV₂ : finrank K V₂ = 1) {L₁ : Submodule R V₁}
    {L₂ : Submodule R V₂} (h₁ : IsLineLattice K L₁) (h₂ : IsLineLattice K L₂) (μ : V₁ ≃ₗ[K] V₂)
    {N : ℕ} (hN : N ≠ 0) {c : K}
    (hΦ : (powLattice K L₁ N).map
        ((c • PiTensorProduct.map fun _ : Fin N => (μ : V₁ →ₗ[K] V₂)).restrictScalars R) =
      powLattice K L₂ N) :
    L₁.map ((μ : V₁ →ₗ[K] V₂).restrictScalars R) = L₂ ↔ spanSingleton R⁰ c = 1 := by
  obtain ⟨I, s, hI, hs, rfl⟩ := h₁
  have hμs : μ s ≠ 0 := by simpa using hs
  obtain ⟨J, hJ, rfl⟩ := h₂.exists_eq_lineSpan hV₂ hμs
  rw [map_scaledTensorPower_lineSpan, powLattice_lineSpan] at hΦ
  have hΦ' : I ^ N * spanSingleton R⁰ c = J ^ N := by
    have := eq_of_lineSpan_eq (tprod_const_ne_zero hμs N) hΦ
    refine coeToSubmodule_injective ?_
    dsimp only
    rw [coe_mul, coe_pow, coe_pow, coe_spanSingleton]
    exact this
  rw [lineSpan_map]
  constructor
  · intro h
    have hIJ : I = J := coeToSubmodule_injective (eq_of_lineSpan_eq hμs (by simpa using h))
    rw [hIJ] at hΦ'
    exact mul_left_cancel₀ (pow_ne_zero N hJ) (hΦ'.trans (mul_one _).symm)
  · intro hc
    rw [hc, mul_one] at hΦ'
    rw [eq_of_pow_eq_pow hN hJ hΦ']
    rfl

/-- **Generic-section descent for the Mumford isomorphism (Part VI).** Let `μ : V₁ ≃ V₂` be a
`K`-linear isomorphism of `K`-lines carrying invertible lattices `L₁, L₂`. If for some `N ≠ 0`
and some unit `u` of `R` the map `u μ^{⊗N}` carries `L₁^{⊗N}` onto `L₂^{⊗N}`, then `μ` carries
`L₁` onto `L₂`. -/
theorem mumford_generic_section_descent (hV₂ : finrank K V₂ = 1) {L₁ : Submodule R V₁}
    {L₂ : Submodule R V₂} (h₁ : IsLineLattice K L₁) (h₂ : IsLineLattice K L₂) (μ : V₁ ≃ₗ[K] V₂)
    {N : ℕ} (hN : N ≠ 0) (u : Rˣ)
    (hΦ : (powLattice K L₁ N).map ((algebraMap R K u •
        PiTensorProduct.map fun _ : Fin N => (μ : V₁ →ₗ[K] V₂)).restrictScalars R) =
      powLattice K L₂ N) :
    L₁.map ((μ : V₁ →ₗ[K] V₂).restrictScalars R) = L₂ :=
  (integral_iff_spanSingleton_eq_one hV₂ h₁ h₂ μ hN hΦ).mpr (spanSingleton_algebraMap_unit u)

/-- **The integral Mumford isomorphism** `L₁ ≃ₗ[R] L₂` obtained from the descent: the restriction
of `μ`. -/
noncomputable def mumfordLatticeEquiv {L₁ : Submodule R V₁} {L₂ : Submodule R V₂}
    (μ : V₁ ≃ₗ[K] V₂) (h : L₁.map ((μ : V₁ →ₗ[K] V₂).restrictScalars R) = L₂) :
    L₁ ≃ₗ[R] L₂ :=
  ((μ.restrictScalars R).submoduleMap L₁).trans (LinearEquiv.ofEq _ _ h)

omit [IsDedekindDomain R] [IsFractionRing R K] in
@[simp] lemma mumfordLatticeEquiv_apply {L₁ : Submodule R V₁} {L₂ : Submodule R V₂}
    (μ : V₁ ≃ₗ[K] V₂) (h : L₁.map ((μ : V₁ →ₗ[K] V₂).restrictScalars R) = L₂) (x : L₁) :
    (mumfordLatticeEquiv μ h x : V₂) = μ x :=
  rfl

end Descent

section Trivialization

variable {V : Type*} [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]

/-- **`M_X` form of the descent.** If `Φ_N` generates `M_X^{⊗N}` and equals `u μ_K^{⊗N}` for a unit
`u`, then the generic section `μ_K` generates `M_X`. -/
theorem mumfordSection_generates (hV : finrank K V = 1) {M : Submodule R V}
    (hM : IsLineLattice K M) {μ : V} (hμ : μ ≠ 0) {N : ℕ} (hN : N ≠ 0) (u : Rˣ)
    (hΦ : powLattice K M N = R ∙ ((u : R) • PiTensorProduct.tprod K fun _ : Fin N => μ)) :
    M = R ∙ μ :=
  rationalSection_integral_of_tensorPower_integral hV hM hμ hN u hΦ

/-- The trivialization `M_X ≃ₗ[R] R`, `μ_K ↦ 1`. -/
noncomputable def mumfordTrivialization (hV : finrank K V = 1) {M : Submodule R V}
    (hM : IsLineLattice K M) {μ : V} (hμ : μ ≠ 0) {N : ℕ} (hN : N ≠ 0) (u : Rˣ)
    (hΦ : powLattice K M N = R ∙ ((u : R) • PiTensorProduct.tprod K fun _ : Fin N => μ)) :
    M ≃ₗ[R] R :=
  latticeEquivOfGenerator K (mumfordSection_generates hV hM hμ hN u hΦ) hμ

/-- **The `𝒪(-Δ)` correction of orders.** For the line `M' = J · μ` and the discriminant divisor
`δ`, the section `μ ⊗ 1_Δ^∨` of `M' ⊗ 𝒪(Δ)^∨` has order `ord_v(μ) - δ_v`. -/
theorem sectionOrd_mumford_correction (v : HeightOneSpectrum R) {J : FractionalIdeal R⁰ K}
    (hJ : J ≠ 0) {μ : V} (hμ : μ ≠ 0) (δ : HeightOneSpectrum R →₀ ℤ) :
    sectionOrd K v (tensorLattice K (lineSpan (J : Submodule R K) μ)
        (dualLattice K (divisorLine K δ))) (μ ⊗ₜ[K] (LinearMap.id : Module.Dual K K)) =
      sectionOrd K v (lineSpan (J : Submodule R K) μ) μ - δ v := by
  have hid : (LinearMap.id : Module.Dual K K) ≠ 0 := by
    intro h
    have := LinearMap.congr_fun h 1
    simp at this
  rw [divisorLine, dualLattice_lineSpan (Module.finrank_self K) (divisorIdeal_ne_zero (-δ)) (s := (1 : K))
      (φ := LinearMap.id) (LinearMap.id_apply _),
    sectionOrd_tensorLattice v hJ (inv_ne_zero (divisorIdeal_ne_zero _)) hμ hid,
    sectionOrd_lineSpan v _ hid, count_inv, count_divisorIdeal, Finsupp.neg_apply]
  ring

/-- **Before and after the correction.** The corrected section `μ ⊗ 1_Δ^∨` has order `0` at `v`
iff `μ` has order `δ_v` there. -/
theorem sectionOrd_mumford_correction_eq_zero_iff (v : HeightOneSpectrum R)
    {J : FractionalIdeal R⁰ K} (hJ : J ≠ 0) {μ : V} (hμ : μ ≠ 0) (δ : HeightOneSpectrum R →₀ ℤ) :
    sectionOrd K v (tensorLattice K (lineSpan (J : Submodule R K) μ)
        (dualLattice K (divisorLine K δ))) (μ ⊗ₜ[K] (LinearMap.id : Module.Dual K K)) = 0 ↔
      sectionOrd K v (lineSpan (J : Submodule R K) μ) μ = δ v := by
  rw [sectionOrd_mumford_correction v hJ hμ δ, sub_eq_zero]

end Trivialization

open Classical in
/-- **Node regression for the discriminant line.** Let finitely many nodes `z` lie over `v`, with
thickness `e_z` and residue degree `f_z`. Then the canonical section of `𝒪(Δ)` has order
`Σ_z e_z f_z` at `v` and order `0` at every other place. For one rational node of thickness one
this is `1`: one copy of the prime. -/
theorem discriminant_node_order (v w : HeightOneSpectrum R) {Z : Type*} [Fintype Z]
    (e f : Z → ℕ) :
    sectionOrd K w (divisorLine K (Finsupp.single v (∑ z, (e z * f z : ℤ)))) (1 : K) =
      if w = v then ∑ z, (e z * f z : ℤ) else 0 := by
  rw [sectionOrd_divisorLine]
  by_cases h : w = v
  · rw [h, Finsupp.single_eq_same, if_pos rfl]
  · rw [Finsupp.single_eq_of_ne h, if_neg h]

/-- **The determinant layer inside the line model.** For a lattice `Λ` in a finite-dimensional
`K`-space with reference basis `b`, the existing `detIdeal b Λ` is the coefficient ideal of an
invertible lattice in the `K`-line `K`. Through the frame `b.det`, this is `⋀^{top} Λ` inside its
canonical `K`-line `⋀^{top} V`. -/
theorem isLineLattice_detIdeal {V : Type*} [AddCommGroup V] [Module K V] [Module R V]
    [IsScalarTower R K V] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K V)
    (Λ : Submodule R V) [hΛ : Λ.IsLattice K] :
    IsLineLattice K (lineSpan (DRR.detIdeal b Λ) (1 : K)) := by
  have hfg : (DRR.detIdeal b Λ).FG := DRR.detIdeal_fg b Λ hΛ.fg
  let J : FractionalIdeal R⁰ K := ⟨DRR.detIdeal b Λ, isFractional_of_fg hfg⟩
  refine ⟨J, 1, ?_, one_ne_zero, rfl⟩
  intro hJ
  apply DRR.detIdeal_ne_bot b Λ hΛ.span_eq_top
  have : (J : Submodule R K) = ((0 : FractionalIdeal R⁰ K) : Submodule R K) := by rw [hJ]
  rw [coe_zero] at this
  exact this

end ArithCoh.Mumford
