module

public import RequestProject.DRR.InsertionMaps.ExactRow
public import Mathlib.Algebra.Ring.Invertible
public import Mathlib.Tactic.Module

/-!
# Actual eigenspace splitting and exactness for a linear involution

When two is invertible, the half-sum and half-difference projectors construct
the plus and minus eigenspaces of an actual linear involution. Commuting maps
preserve these projectors. Projecting a preimage proves surjectivity and
exactness on each eigenspace, giving actual short exact rows for determinant
insertion. No fixed-point formula or Mumford comparison is an input or output.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.Mumford.InvolutionSplit

variable {R : Type*} [CommRing R]
  {M N P : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- The actual kernel defining the invariant submodule. -/
def plusSubmodule (τ : M →ₗ[R] M) : Submodule R M :=
  LinearMap.ker (τ - LinearMap.id)

/-- The actual kernel defining the anti-invariant submodule. -/
def minusSubmodule (τ : M →ₗ[R] M) : Submodule R M :=
  LinearMap.ker (τ + LinearMap.id)

@[simp] theorem mem_plusSubmodule (τ : M →ₗ[R] M) (x : M) :
    x ∈ plusSubmodule τ ↔ τ x = x := by
  simp [plusSubmodule, LinearMap.mem_ker, sub_eq_zero]

@[simp] theorem mem_minusSubmodule (τ : M →ₗ[R] M) (x : M) :
    x ∈ minusSubmodule τ ↔ τ x = -x := by
  simp [minusSubmodule, LinearMap.mem_ker, add_eq_zero_iff_eq_neg]

section Projectors

variable [Invertible (2 : R)]

/-- The canonical half-sum projector, before restricting its target. -/
def plusProjector (τ : M →ₗ[R] M) : M →ₗ[R] M :=
  (⅟2 : R) • (LinearMap.id + τ)

/-- The canonical half-difference projector, before restricting its target. -/
def minusProjector (τ : M →ₗ[R] M) : M →ₗ[R] M :=
  (⅟2 : R) • (LinearMap.id - τ)

@[simp] theorem plusProjector_apply (τ : M →ₗ[R] M) (x : M) :
    plusProjector τ x = (⅟2 : R) • (x + τ x) := rfl

@[simp] theorem minusProjector_apply (τ : M →ₗ[R] M) (x : M) :
    minusProjector τ x = (⅟2 : R) • (x - τ x) := rfl

theorem plusProjector_mem (τ : M →ₗ[R] M) (hτ : Function.Involutive τ) (x : M) :
    plusProjector τ x ∈ plusSubmodule τ := by
  rw [mem_plusSubmodule, plusProjector_apply, map_smul, map_add, hτ x, add_comm]

theorem minusProjector_mem (τ : M →ₗ[R] M) (hτ : Function.Involutive τ) (x : M) :
    minusProjector τ x ∈ minusSubmodule τ := by
  rw [mem_minusSubmodule, minusProjector_apply, map_smul, map_sub, hτ x]
  module

theorem plusProjector_add_minusProjector (τ : M →ₗ[R] M) (x : M) :
    plusProjector τ x + minusProjector τ x = x := by
  calc
    _ = (⅟2 : R) • ((2 : R) • x) := by
      simp only [plusProjector_apply, minusProjector_apply]
      module
    _ = x := by rw [smul_smul, invOf_mul_self, one_smul]

theorem plusProjector_of_plus (τ : M →ₗ[R] M) {x : M}
    (hx : x ∈ plusSubmodule τ) : plusProjector τ x = x := by
  rw [plusProjector_apply, (mem_plusSubmodule τ x).mp hx,
    ← two_smul R x, smul_smul, invOf_mul_self, one_smul]

theorem minusProjector_of_plus (τ : M →ₗ[R] M) {x : M}
    (hx : x ∈ plusSubmodule τ) : minusProjector τ x = 0 := by
  simp [minusProjector_apply, (mem_plusSubmodule τ x).mp hx]

theorem plusProjector_of_minus (τ : M →ₗ[R] M) {x : M}
    (hx : x ∈ minusSubmodule τ) : plusProjector τ x = 0 := by
  simp [plusProjector_apply, (mem_minusSubmodule τ x).mp hx]

theorem minusProjector_of_minus (τ : M →ₗ[R] M) {x : M}
    (hx : x ∈ minusSubmodule τ) : minusProjector τ x = x := by
  rw [minusProjector_apply, (mem_minusSubmodule τ x).mp hx, sub_neg_eq_add,
    ← two_smul R x, smul_smul, invOf_mul_self, one_smul]

/-- The half-sum lands in the actual invariant kernel. -/
def plusProjection (τ : M →ₗ[R] M) (hτ : Function.Involutive τ) :
    M →ₗ[R] plusSubmodule τ :=
  (plusProjector τ).codRestrict _ (plusProjector_mem τ hτ)

/-- The half-difference lands in the actual anti-invariant kernel. -/
def minusProjection (τ : M →ₗ[R] M) (hτ : Function.Involutive τ) :
    M →ₗ[R] minusSubmodule τ :=
  (minusProjector τ).codRestrict _ (minusProjector_mem τ hτ)

@[simp] theorem plusProjection_coe (τ : M →ₗ[R] M) (hτ : Function.Involutive τ)
    (x : M) : (plusProjection τ hτ x : M) = plusProjector τ x := rfl

@[simp] theorem minusProjection_coe (τ : M →ₗ[R] M) (hτ : Function.Involutive τ)
    (x : M) : (minusProjection τ hτ x : M) = minusProjector τ x := rfl

/-- The canonical eigenspace decomposition; its inverse adds the two vectors. -/
def decomposition (τ : M →ₗ[R] M) (hτ : Function.Involutive τ) :
    M ≃ₗ[R] plusSubmodule τ × minusSubmodule τ where
  toFun x := (plusProjection τ hτ x, minusProjection τ hτ x)
  invFun x := (x.1 : M) + (x.2 : M)
  left_inv := plusProjector_add_minusProjector τ
  right_inv x := by
    apply Prod.ext <;> apply Subtype.ext
    · change plusProjector τ ((x.1 : M) + (x.2 : M)) = (x.1 : M)
      rw [map_add, plusProjector_of_plus τ x.1.property,
        plusProjector_of_minus τ x.2.property, add_zero]
    · change minusProjector τ ((x.1 : M) + (x.2 : M)) = (x.2 : M)
      rw [map_add, minusProjector_of_plus τ x.1.property,
        minusProjector_of_minus τ x.2.property, zero_add]
  map_add' x y := Prod.ext (map_add _ x y) (map_add _ x y)
  map_smul' r x := Prod.ext (map_smul _ r x) (map_smul _ r x)

@[simp] theorem decomposition_symm_apply (τ : M →ₗ[R] M)
    (hτ : Function.Involutive τ) (x : plusSubmodule τ × minusSubmodule τ) :
    (decomposition τ hτ).symm x = (x.1 : M) + (x.2 : M) := rfl

end Projectors

section CommutingMaps

variable (τ : M →ₗ[R] M) (σ : N →ₗ[R] N) (f : M →ₗ[R] N)
  (hf : f ∘ₗ τ = σ ∘ₗ f)

include hf

theorem commuting_apply (x : M) : f (τ x) = σ (f x) := by
  simpa only [LinearMap.comp_apply] using LinearMap.congr_fun hf x

/-- Restriction of an actual commuting map to the invariant kernels. -/
def plusMap : plusSubmodule τ →ₗ[R] plusSubmodule σ :=
  f.restrict (fun x hx => by
    rw [mem_plusSubmodule] at hx ⊢
    rw [← commuting_apply τ σ f hf x, hx])

/-- Restriction of an actual commuting map to the anti-invariant kernels. -/
def minusMap : minusSubmodule τ →ₗ[R] minusSubmodule σ :=
  f.restrict (fun x hx => by
    rw [mem_minusSubmodule] at hx ⊢
    rw [← commuting_apply τ σ f hf x, hx, map_neg])

@[simp] theorem plusMap_coe (x : plusSubmodule τ) :
    (plusMap τ σ f hf x : N) = f x := rfl

@[simp] theorem minusMap_coe (x : minusSubmodule τ) :
    (minusMap τ σ f hf x : N) = f x := rfl

theorem plusMap_injective (hi : Function.Injective f) :
    Function.Injective (plusMap τ σ f hf) := by
  intro x y h
  exact Subtype.ext (hi (congrArg Subtype.val h))

theorem minusMap_injective (hi : Function.Injective f) :
    Function.Injective (minusMap τ σ f hf) := by
  intro x y h
  exact Subtype.ext (hi (congrArg Subtype.val h))

variable [Invertible (2 : R)]

theorem map_plusProjector (x : M) :
    f (plusProjector τ x) = plusProjector σ (f x) := by
  simp only [plusProjector_apply, map_smul, map_add]
  rw [commuting_apply τ σ f hf x]

theorem map_minusProjector (x : M) :
    f (minusProjector τ x) = minusProjector σ (f x) := by
  simp only [minusProjector_apply, map_smul, map_sub]
  rw [commuting_apply τ σ f hf x]

/-- Naturality of the actual decomposition under commuting linear maps. -/
theorem decomposition_natural (hτ : Function.Involutive τ) (hσ : Function.Involutive σ)
    (x : M) :
    decomposition σ hσ (f x) =
      (plusMap τ σ f hf (decomposition τ hτ x).1,
        minusMap τ σ f hf (decomposition τ hτ x).2) := by
  apply Prod.ext <;> apply Subtype.ext
  · exact (map_plusProjector τ σ f hf x).symm
  · exact (map_minusProjector τ σ f hf x).symm

/-- Surjectivity follows by projecting any actual preimage. -/
theorem plusMap_surjective (hτ : Function.Involutive τ) (hs : Function.Surjective f) :
    Function.Surjective (plusMap τ σ f hf) := by
  intro y
  obtain ⟨x, hx⟩ := hs y
  refine ⟨plusProjection τ hτ x, ?_⟩
  apply Subtype.ext
  change f (plusProjector τ x) = (y : N)
  rw [map_plusProjector τ σ f hf, hx, plusProjector_of_plus σ y.property]

/-- Surjectivity on the anti-invariant part uses the half-difference preimage. -/
theorem minusMap_surjective (hτ : Function.Involutive τ) (hs : Function.Surjective f) :
    Function.Surjective (minusMap τ σ f hf) := by
  intro y
  obtain ⟨x, hx⟩ := hs y
  refine ⟨minusProjection τ hτ x, ?_⟩
  apply Subtype.ext
  change f (minusProjector τ x) = (y : N)
  rw [map_minusProjector τ σ f hf, hx, minusProjector_of_minus σ y.property]

end CommutingMaps

section ExactRows

variable [Invertible (2 : R)]
  (τ : M →ₗ[R] M) (σ : N →ₗ[R] N) (ρ : P →ₗ[R] P)
  (hτ : Function.Involutive τ)
  (f : M →ₗ[R] N) (g : N →ₗ[R] P)
  (hf : f ∘ₗ τ = σ ∘ₗ f) (hg : g ∘ₗ σ = ρ ∘ₗ g)

include hτ

/-- Exactness of a genuine equivariant pair descends to the invariant kernels. -/
theorem plusMap_exact (he : Function.Exact f g) :
    Function.Exact (plusMap τ σ f hf) (plusMap σ ρ g hg) := by
  intro y
  constructor
  · intro hy
    have hgy : g (y : N) = 0 := congrArg Subtype.val hy
    obtain ⟨x, hx⟩ := (he y).mp hgy
    refine ⟨plusProjection τ hτ x, ?_⟩
    apply Subtype.ext
    change f (plusProjector τ x) = (y : N)
    rw [map_plusProjector τ σ f hf, hx, plusProjector_of_plus σ y.property]
  · rintro ⟨x, rfl⟩
    apply Subtype.ext
    exact he.apply_apply_eq_zero x

/-- Exactness also descends to the actual anti-invariant kernels. -/
theorem minusMap_exact (he : Function.Exact f g) :
    Function.Exact (minusMap τ σ f hf) (minusMap σ ρ g hg) := by
  intro y
  constructor
  · intro hy
    have hgy : g (y : N) = 0 := congrArg Subtype.val hy
    obtain ⟨x, hx⟩ := (he y).mp hgy
    refine ⟨minusProjection τ hτ x, ?_⟩
    apply Subtype.ext
    change f (minusProjector τ x) = (y : N)
    rw [map_minusProjector τ σ f hf, hx, minusProjector_of_minus σ y.property]
  · rintro ⟨x, rfl⟩
    apply Subtype.ext
    exact he.apply_apply_eq_zero x

open ArithCoh.DRR.InsertionMaps

/-- The actual invariant short exact row, ready for determinant insertion. -/
def plusExactRow (E : ExactRow R M N P)
    (hσ : Function.Involutive σ)
    (hi : E.i ∘ₗ τ = σ ∘ₗ E.i) (hq : E.q ∘ₗ σ = ρ ∘ₗ E.q) :
    ExactRow R (plusSubmodule τ) (plusSubmodule σ) (plusSubmodule ρ) where
  i := plusMap τ σ E.i hi
  q := plusMap σ ρ E.q hq
  injective := plusMap_injective τ σ E.i hi E.injective
  surjective := plusMap_surjective σ ρ E.q hq hσ E.surjective
  exact := plusMap_exact τ σ ρ hτ E.i E.q hi hq E.exact

/-- The actual anti-invariant short exact row, ready for determinant insertion. -/
def minusExactRow (E : ExactRow R M N P)
    (hσ : Function.Involutive σ)
    (hi : E.i ∘ₗ τ = σ ∘ₗ E.i) (hq : E.q ∘ₗ σ = ρ ∘ₗ E.q) :
    ExactRow R (minusSubmodule τ) (minusSubmodule σ) (minusSubmodule ρ) where
  i := minusMap τ σ E.i hi
  q := minusMap σ ρ E.q hq
  injective := minusMap_injective τ σ E.i hi E.injective
  surjective := minusMap_surjective σ ρ E.q hq hσ E.surjective
  exact := minusMap_exact τ σ ρ hτ E.i E.q hi hq E.exact

end ExactRows

section TrivialQuotient

variable [Invertible (2 : R)]

/-- A vector anti-invariant under the identity action is zero. -/
theorem minusSubmodule_id_coe_eq_zero (x : minusSubmodule (LinearMap.id : M →ₗ[R] M)) :
    (x : M) = 0 := by
  have hx := minusProjector_of_minus (LinearMap.id : M →ₗ[R] M) x.property
  simpa only [minusProjector_apply, LinearMap.id_apply, sub_self, smul_zero] using hx.symm

open ArithCoh.DRR.InsertionMaps

variable (τ : M →ₗ[R] M) (σ : N →ₗ[R] N) (hτ : Function.Involutive τ)
  (E : ExactRow R M N P) (hi : E.i ∘ₗ τ = σ ∘ₗ E.i)
  (hq : E.q ∘ₗ σ = E.q)

include hτ hq

/-- Trivial quotient action forces the actual restricted inclusion to be onto. -/
theorem minusInclusion_surjective : Function.Surjective (minusMap τ σ E.i hi) := by
  have hq' : E.q ∘ₗ σ = (LinearMap.id : P →ₗ[R] P) ∘ₗ E.q := by
    simpa only [LinearMap.id_comp] using hq
  have he := minusMap_exact τ σ (LinearMap.id : P →ₗ[R] P) hτ E.i E.q hi hq' E.exact
  intro y
  apply (he y).mp
  apply Subtype.ext
  exact minusSubmodule_id_coe_eq_zero (minusMap σ LinearMap.id E.q hq' y)

/-- The actual inclusion identifies the two minus parts when the quotient
action is trivial. Its inverse is fixed by injectivity, without a chosen section. -/
def minusInclusionEquiv : minusSubmodule τ ≃ₗ[R] minusSubmodule σ :=
  LinearEquiv.ofBijective (minusMap τ σ E.i hi)
    ⟨minusMap_injective τ σ E.i hi E.injective,
      minusInclusion_surjective τ σ hτ E hi hq⟩

@[simp] theorem minusInclusionEquiv_coe (x : minusSubmodule τ) :
    (minusInclusionEquiv τ σ hτ E hi hq x : N) = E.i x := rfl

/-- Any ordinary preimage gives the same canonical inverse after applying
the half-difference projector. This is the local ideal-minus/structure-minus map. -/
theorem minusInclusionEquiv_symm_preimage (y : minusSubmodule σ) (x : M)
    (hx : E.i x = (y : N)) :
    (minusInclusionEquiv τ σ hτ E hi hq).symm y = minusProjection τ hτ x := by
  apply (minusInclusionEquiv τ σ hτ E hi hq).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  change (y : N) = E.i (minusProjector τ x)
  rw [map_minusProjector τ σ E.i hi, hx, minusProjector_of_minus σ y.property]

end TrivialQuotient

end ArithCoh.Mumford.InvolutionSplit
