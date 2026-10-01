module

public import RequestProject.Arith.Codifferent

/-!
# Round 4B: the codifferent of a number field

Let `K` be a number field and `𝓞 K` its ring of integers.  The Round-1 inverse-different module
is `Dinv ℤ (𝓞 K) = Hom_ℤ(𝓞 K, ℤ)` with `(a • φ)(b) = φ(a * b)`.  Mathlib's number-theoretic
codifferent is the fractional ideal

  `codifferent K := FractionalIdeal.dual ℤ ℚ 1 = { x ∈ K | Tr_{K/ℚ}(x · 𝓞 K) ⊆ ℤ }`.

Main results.

* `tracePairing K : 𝓞 K →ₗ[ℤ] 𝓞 K →ₗ[ℤ] ℤ`, `(a, b) ↦ Tr(ab)`, integral by Mathlib's `intTrace`.
* `mem_codifferent_iff`: the codifferent is exactly the trace-dual lattice.
* **(N1)** `codifferentEquivZDual K : codifferent K ≃ₗ[𝓞 K] Dinv ℤ (𝓞 K)`,
  `x ↦ (a ↦ Tr_{K/ℚ}(x a))`; injectivity and surjectivity are proved separately
  (`traceFunctional_injective`, `traceFunctional_surjective`).
* `codifferent_isUnit`: the codifferent is an invertible fractional ideal.
* **(N2)** `dinv_invertible`, `dinv_projective`: `Dinv ℤ (𝓞 K)` is an invertible, hence finite
  projective, `𝓞 K`-module; `dinv_finrank_baseChange`: it has rank one
  (`dinv_rank_eq_one`, `dinv_finrank_baseChange`).
* **(N3)** `dinv_finite`, `dinv_finitePresentation`.
* **(N4)** `numberField_codifferentDualEquiv` and its comparison with the trace-dual route
  `traceDualEquiv_eq_round1`.

No generator of the codifferent is chosen anywhere.  An integral basis is used only inside the
proof of surjectivity of the canonically defined map `x ↦ Tr(x ·)`.
-/

@[expose] public section

noncomputable section

open NumberField nonZeroDivisors TensorProduct

namespace ArithCoh.NF

variable (K : Type*) [Field K] [NumberField K]

/-- The Round-1 inverse different of the ring of integers, `Hom_ℤ(𝓞 K, ℤ)`. -/
abbrev DinvK : Type _ := Dinv ℤ (𝓞 K)

/-! ### The integral trace pairing -/

/-- **The trace pairing** `𝓞 K × 𝓞 K → ℤ`, `(a, b) ↦ Tr_{K/ℚ}(a b)`, integral-valued via
Mathlib's integral trace `Algebra.intTrace`. -/
def tracePairing : 𝓞 K →ₗ[ℤ] 𝓞 K →ₗ[ℤ] ℤ :=
  (LinearMap.mul ℤ (𝓞 K)).compr₂ (Algebra.intTrace ℤ (𝓞 K))

/-- The trace pairing computes the field trace: `(Tr(ab) : ℚ) = Tr_{K/ℚ}(a b)`. -/
theorem tracePairing_apply (a b : 𝓞 K) :
    ((tracePairing K a b : ℤ) : ℚ) = Algebra.trace ℚ K ((a : K) * b) := by
  have := Algebra.algebraMap_intTrace (A := ℤ) (K := ℚ) (L := K) (B := 𝓞 K) (a * b)
  simpa [tracePairing] using this

/-! ### The number-theoretic codifferent -/

/-- **The codifferent** (inverse different) of `K`, Mathlib's trace-dual fractional ideal
`FractionalIdeal.dual ℤ ℚ 1`. -/
abbrev codifferent : FractionalIdeal (𝓞 K)⁰ K := FractionalIdeal.dual ℤ ℚ 1

/-- The codifferent as an `𝓞 K`-submodule of `K`. -/
abbrev codiffSub : Submodule (𝓞 K) K := (codifferent K : Submodule (𝓞 K) K)

/-- The codifferent is the trace-dual lattice `{x ∈ K | ∀ a ∈ 𝓞 K, Tr(x a) ∈ ℤ}`. -/
theorem mem_codifferent_iff (x : K) :
    x ∈ codifferent K ↔ ∀ a : 𝓞 K, Algebra.trace ℚ K (x * a) ∈ Set.range (Int.cast : ℤ → ℚ) := by
  rw [FractionalIdeal.mem_dual (zero_ne_one' (FractionalIdeal (𝓞 K)⁰ K)).symm]
  constructor
  · intro h a
    obtain ⟨n, hn⟩ := h (a : K) (FractionalIdeal.mem_one_iff _ |>.mpr ⟨a, rfl⟩)
    exact ⟨n, by simpa using hn⟩
  · intro h y hy
    obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hy
    obtain ⟨n, hn⟩ := h a
    exact ⟨n, by simpa using hn⟩

theorem codifferent_ne_zero : codifferent K ≠ 0 :=
  FractionalIdeal.dual_ne_zero ℤ ℚ (zero_ne_one' (FractionalIdeal (𝓞 K)⁰ K)).symm

/-! ### (N1): the codifferent is the `ℤ`-dual -/

variable {K}

/-- The integer `Tr_{K/ℚ}(x a)` for `x` in the codifferent. -/
def traceVal (x : codiffSub K) (a : 𝓞 K) : ℤ :=
  ((mem_codifferent_iff K x).mp x.2 a).choose

theorem traceVal_spec (x : codiffSub K) (a : 𝓞 K) :
    (traceVal x a : ℚ) = Algebra.trace ℚ K ((x : K) * a) :=
  ((mem_codifferent_iff K x).mp x.2 a).choose_spec

theorem trace_mul_zsmul (x : K) (m : ℤ) (a : 𝓞 K) :
    Algebra.trace ℚ K (x * ↑(m • a)) = m * Algebra.trace ℚ K (x * a) := by
  rw [show ((m • a : 𝓞 K) : K) = m • (a : K) by push_cast [zsmul_eq_mul]; rfl, mul_smul_comm,
    map_zsmul, zsmul_eq_mul]

theorem traceVal_eq_iff (x : codiffSub K) (a : 𝓞 K) (n : ℤ) :
    traceVal x a = n ↔ (n : ℚ) = Algebra.trace ℚ K ((x : K) * a) := by
  rw [← traceVal_spec, eq_comm, Int.cast_inj, eq_comm]

/-- The trace functional `a ↦ Tr_{K/ℚ}(x a)` attached to `x` in the codifferent. -/
def traceFunctional (x : codiffSub K) : DinvK K :=
  Dinv.of
    { toFun := traceVal x
      map_add' := fun a b => by
        rw [traceVal_eq_iff]; push_cast [traceVal_spec]; rw [mul_add, map_add]
      map_smul' := fun m a => by
        rw [traceVal_eq_iff, trace_mul_zsmul, ← traceVal_spec]
        simp }

@[simp] theorem traceFunctional_apply (x : codiffSub K) (a : 𝓞 K) :
    traceFunctional x a = traceVal x a := rfl

theorem traceFunctional_apply_cast (x : codiffSub K) (a : 𝓞 K) :
    (traceFunctional x a : ℚ) = Algebra.trace ℚ K ((x : K) * a) := traceVal_spec x a

/-- A ℚ-valued functional on `K` vanishing on `𝓞 K` vanishes. -/
theorem linearMap_eq_of_ringOfIntegers {f g : K →ₗ[ℚ] ℚ}
    (h : ∀ a : 𝓞 K, f a = g a) : f = g :=
  (integralBasis K).ext fun i => by rw [integralBasis_apply]; exact h _

/-- **(N1), injectivity.** -/
theorem traceFunctional_injective : Function.Injective (traceFunctional (K := K)) := by
  intro x y hxy
  have key : Algebra.traceForm ℚ K (x - y : K) = 0 := by
    apply linearMap_eq_of_ringOfIntegers
    intro a
    have := congrArg (fun φ : DinvK K => (φ a : ℚ)) hxy
    simp only [traceFunctional_apply_cast] at this
    simp [this]
  have h0 := (traceForm_nondegenerate ℚ K).1 _ (fun z => by rw [key]; rfl)
  exact Subtype.ext (sub_eq_zero.mp h0)

/-- **(N1), surjectivity**: every `φ ∈ Hom_ℤ(𝓞 K, ℤ)` is `Tr(x ·)` for some `x` in the
codifferent.  (The witness is built from an integral basis and its trace-dual basis, but the map
being shown surjective is the canonical one.) -/
theorem traceFunctional_surjective : Function.Surjective (traceFunctional (K := K)) := by
  classical
  intro φ
  let b := integralBasis K
  let bd := (Algebra.traceForm ℚ K).dualBasis (traceForm_nondegenerate ℚ K) b
  let x : K := ∑ i, ((φ (RingOfIntegers.basis K i) : ℤ) : ℚ) • bd i
  -- the two ℤ-linear maps `a ↦ Tr(x a)` and `a ↦ φ a` (into ℚ) agree
  have hx : ∀ a : 𝓞 K, Algebra.trace ℚ K (x * a) = (φ a : ℚ) := by
    let f : 𝓞 K →ₗ[ℤ] ℚ :=
      ((Algebra.traceForm ℚ K x).restrictScalars ℤ).comp
        ((Algebra.linearMap (𝓞 K) K).restrictScalars ℤ)
    let g : 𝓞 K →ₗ[ℤ] ℚ := (Algebra.linearMap ℤ ℚ).comp (Dinv.toLin φ)
    have hfg : f = g := by
      refine (RingOfIntegers.basis K).ext fun j => ?_
      simp only [f, g, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars,
        Algebra.linearMap_apply, Dinv.toLin_apply, eq_intCast]
      have hbj : (algebraMap (𝓞 K) K) (RingOfIntegers.basis K j) = b j :=
        (integralBasis_apply K j).symm
      rw [hbj, map_sum, LinearMap.sum_apply]
      simp_rw [LinearMap.map_smul, LinearMap.smul_apply, bd,
        LinearMap.BilinForm.apply_dualBasis_left (traceForm_nondegenerate ℚ K) b, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      simp
    intro a
    have := LinearMap.congr_fun hfg a
    simpa [f, g] using this
  have hmem : x ∈ codifferent K :=
    (mem_codifferent_iff K x).mpr fun a => ⟨φ a, (hx a).symm⟩
  refine ⟨⟨x, hmem⟩, Dinv.ext fun a => ?_⟩
  rw [traceFunctional_apply, traceVal_eq_iff]
  exact (hx a).symm

variable (K)

/-- **(N1) The codifferent is the `ℤ`-dual of `𝓞 K`.**  The `𝓞 K`-linear equivalence
`codifferent(K) ≃ Hom_ℤ(𝓞 K, ℤ)`, `x ↦ (a ↦ Tr_{K/ℚ}(x a))`, onto the Round-1 module
`Dinv ℤ (𝓞 K)` with its Round-1 action `(a • φ)(b) = φ(a b)`. -/
def codifferentEquivZDual : codiffSub K ≃ₗ[𝓞 K] DinvK K :=
  LinearEquiv.ofBijective
    { toFun := traceFunctional
      map_add' := fun x y => Dinv.ext fun a => by
        rw [Dinv.add_apply, traceFunctional_apply, traceVal_eq_iff]
        push_cast [traceFunctional_apply_cast, traceVal_spec]
        rw [add_mul, map_add]
      map_smul' := fun c x => Dinv.ext fun a => by
        rw [RingHom.id_apply, Dinv.smul_apply, traceFunctional_apply, traceFunctional_apply,
          traceVal_eq_iff, traceVal_spec]
        congr 1
        rw [Submodule.coe_smul, Algebra.smul_def]
        push_cast; ring_nf }
    ⟨traceFunctional_injective, traceFunctional_surjective⟩

@[simp] theorem codifferentEquivZDual_apply (x : codiffSub K) (a : 𝓞 K) :
    (codifferentEquivZDual K x a : ℚ) = Algebra.trace ℚ K ((x : K) * a) := by
  rw [codifferentEquivZDual, LinearEquiv.ofBijective_apply]
  exact traceVal_spec x a

/-! ### (N2), (N3): invertibility, projectivity, finiteness, rank one -/

/-- The codifferent is an invertible fractional ideal (nonzero in a Dedekind domain). -/
theorem codifferent_isUnit : IsUnit (codifferent K) :=
  isUnit_iff_ne_zero.mpr (codifferent_ne_zero K)

/-- The codifferent is an invertible `𝓞 K`-submodule of `K`. -/
theorem codiffSub_isUnit : IsUnit (codiffSub K) :=
  (codifferent_isUnit K).map (FractionalIdeal.coeSubmoduleHom (𝓞 K)⁰ K)

/-- The codifferent is an invertible (rank-one projective) `𝓞 K`-module. -/
instance codiffSub_invertible : Module.Invertible (𝓞 K) (codiffSub K) :=
  Module.Invertible.congr (LinearEquiv.ofEq _ _ (codiffSub_isUnit K).unit_spec)

/-- **(N2)** `Dinv ℤ (𝓞 K) = Hom_ℤ(𝓞 K, ℤ)` is an invertible `𝓞 K`-module, transported from the
invertible fractional ideal `codifferent K` along (N1). -/
instance dinv_invertible : Module.Invertible (𝓞 K) (DinvK K) :=
  Module.Invertible.congr (codifferentEquivZDual K)

/-- **(N2) Projectivity of the codifferent**, with no generator chosen. -/
instance dinv_projective : Module.Projective (𝓞 K) (DinvK K) := inferInstance

/-- **(N3) Finiteness of the codifferent.** -/
instance dinv_finite : Module.Finite (𝓞 K) (DinvK K) := inferInstance

/-- **(N3')** `Dinv` is finitely presented over `𝓞 K`. -/
instance dinv_finitePresentation : Module.FinitePresentation (𝓞 K) (DinvK K) :=
  Module.finitePresentation_of_projective _ _

/-- **Rank one.** `K ⊗_{𝓞 K} Dinv` is one-dimensional over `K`. -/
theorem dinv_finrank_baseChange : Module.finrank K (K ⊗[𝓞 K] DinvK K) = 1 :=
  Module.Invertible.finrank_eq_one K _

/-- **Rank one.** `Dinv` has rank one over `𝓞 K`. -/
theorem dinv_rank_eq_one : Module.rank (𝓞 K) (DinvK K) = 1 := by
  have hl : IsLocalizedModule (𝓞 K)⁰ (TensorProduct.mk (𝓞 K) K (DinvK K) 1) :=
    (isLocalizedModule_iff_isBaseChange (𝓞 K)⁰ K _).mpr (TensorProduct.isBaseChange _ _ _)
  rw [← IsLocalizedModule.rank_eq (𝓞 K)⁰ le_rfl (TensorProduct.mk (𝓞 K) K (DinvK K) 1),
    ← IsLocalization.rank_eq K (𝓞 K)⁰ le_rfl]
  have h := dinv_finrank_baseChange K
  have : Module.Finite K (K ⊗[𝓞 K] DinvK K) := Module.finite_of_finrank_eq_succ h
  rw [← Module.finrank_eq_rank, h]
  simp

theorem dinv_finrank_eq_one : Module.finrank (𝓞 K) (DinvK K) = 1 :=
  Module.finrank_eq_of_rank_eq (by rw [dinv_rank_eq_one]; simp)

/-! ### (N4): the Round-1 codifferent duality for number fields -/

variable {K}
variable {M : Type*} [AddCommGroup M] [Module (𝓞 K) M]

/-- **(N4)** `Hom_{𝓞 K}(M, Dinv K) ≃ₗ[ℤ] Hom_ℤ(M, ℤ)`: the Round-1 equivalence specialised to the
ring of integers. -/
def numberField_codifferentDualEquiv : (M →ₗ[𝓞 K] DinvK K) ≃ₗ[ℤ] (M →ₗ[ℤ] ℤ) :=
  codifferentDualEquiv

/-- The trace-dual route: an `𝓞 K`-linear map `f : M → codifferent` gives the integral functional
`m ↦ Tr_{K/ℚ}(f m)`. -/
def traceDualToZDual (f : M →ₗ[𝓞 K] codiffSub K) : M →ₗ[ℤ] ℤ where
  toFun m := traceVal (f m) 1
  map_add' m m' := by
    rw [traceVal_eq_iff]; push_cast [traceVal_spec]; rw [map_add, Submodule.coe_add, add_mul,
      map_add]
  map_smul' z m := by
    rw [traceVal_eq_iff, map_zsmul, Submodule.coe_smul_of_tower, smul_mul_assoc, map_zsmul,
      ← traceVal_spec]
    simp

theorem traceDualToZDual_apply (f : M →ₗ[𝓞 K] codiffSub K) (m : M) :
    (traceDualToZDual f m : ℚ) = Algebra.trace ℚ K (f m : K) := by
  simp [traceDualToZDual, traceVal_spec]

/-- **(N4) regression: ONE codifferent duality.**  The trace-dual route
`f ↦ (m ↦ Tr(f m))` agrees with the Round-1 map applied to `N1 ∘ f`. -/
theorem traceDualEquiv_eq_round1 (f : M →ₗ[𝓞 K] codiffSub K) :
    numberField_codifferentDualEquiv ((codifferentEquivZDual K).toLinearMap ∘ₗ f) =
      traceDualToZDual f := by
  ext m
  rfl

/-- The trace-dual duality `Hom_{𝓞 K}(M, codifferent) ≃ₗ[ℤ] Hom_ℤ(M, ℤ)`, defined as N1 followed
by the Round-1 map; by `traceDualEquiv_eq_round1` it is `f ↦ (m ↦ Tr(f m))`. -/
def traceDualEquiv : (M →ₗ[𝓞 K] codiffSub K) ≃ₗ[ℤ] (M →ₗ[ℤ] ℤ) :=
  ((codifferentEquivZDual K).congrRight.restrictScalars ℤ).trans
    numberField_codifferentDualEquiv

theorem traceDualEquiv_apply (f : M →ₗ[𝓞 K] codiffSub K) :
    traceDualEquiv (K := K) (M := M) f = traceDualToZDual f :=
  traceDualEquiv_eq_round1 f

end ArithCoh.NF
