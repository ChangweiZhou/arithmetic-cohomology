import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic

/-! # R08 (X01 core): the determinant ideal `det M` (worker wF2)

* `frrR08DetSpan M`: the `O_K`-span of all `det(v₁, …, v_r)`, `v_j ∈ M ⊂ K^r` (`Λ^r M ⊂ Λ^r K^r = K`);
  `frrR08DetIdeal M` the same as a fractional ideal.
* `frrR08DetSpan_eq_of_frame`, `frrR08DetIdeal_eq_of_frame`: in a Steinitz frame `M = F · Π J_i`,
  `det M = det F · Π J_i`; **`frrR08DetIdeal_absNorm_of_frame`**: `N(det M) = |N(det F)| · Π N(J_i)`.
-/
noncomputable section
open NumberField Module
open scoped BigOperators Matrix nonZeroDivisors Pointwise

namespace ArithCoh.Deligne.FRR

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}

/-- The matrix whose columns are `v₁, …, v_r ∈ K^r`. -/
def frrR08Cols (v : Fin r → Fin r → K) : Matrix (Fin r) (Fin r) K := Matrix.of fun k j => v j k

/-- **`det M`** of an `O_K`-submodule `M ⊂ K^r`, as an `O_K`-submodule of `K = Λ^r K^r`:
the span of all `det(v₁, …, v_r)`, `v_j ∈ M`. -/
def frrR08DetSpan (M : Submodule (𝓞 K) (Fin r → K)) : Submodule (𝓞 K) K :=
  Submodule.span (𝓞 K) {d | ∃ v : Fin r → M, d = (frrR08Cols fun j => (v j : Fin r → K)).det}

open Classical in
/-- `det M` as a fractional ideal (`0` if it is not fractional; it is, for finitely generated
`M`, `frrR08DetSpan_eq_of_frame`). -/
def frrR08DetIdeal (M : Submodule (𝓞 K) (Fin r → K)) : FractionalIdeal (𝓞 K)⁰ K :=
  if h : IsFractional (𝓞 K)⁰ (frrR08DetSpan M) then ⟨_, h⟩ else 0

omit [NumberField K] in
theorem frrR08_det_mem_prod (J : Fin r → Ideal (𝓞 K)) (X : Matrix (Fin r) (Fin r) (𝓞 K))
    (hX : ∀ k j, X k j ∈ J k) : X.det ∈ ∏ i, J i := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun σ _ => ?_
  refine Submodule.smul_of_tower_mem _ _ ?_
  have h := Ideal.prod_mem_prod (s := Finset.univ) (I := fun i => J (σ i))
    (x := fun i => X (σ i) i) fun i _ => hX (σ i) i
  rwa [Equiv.prod_comp σ (fun i => J i)] at h

variable (M : Submodule (𝓞 K) (Fin r → K))

/-- In a Steinitz frame `M = F · Π J_i`: `det M = det F · Π J_i`. -/
theorem frrR08DetSpan_eq_of_frame (J : Fin r → Ideal (𝓞 K)) (F : Matrix (Fin r) (Fin r) K)
    (hM : ∀ v, v ∈ M ↔ ∃ x : Fin r → 𝓞 K, (∀ i, x i ∈ J i) ∧
      v = F *ᵥ fun i => algebraMap (𝓞 K) K (x i)) :
    frrR08DetSpan M = ((FractionalIdeal.spanSingleton (𝓞 K)⁰ F.det *
      ((∏ i, J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : FractionalIdeal (𝓞 K)⁰ K) :
        Submodule (𝓞 K) K) := by
  classical
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, rfl⟩
    choose x hx hxv using fun j => (hM (v j : Fin r → K)).mp (v j).2
    let X : Matrix (Fin r) (Fin r) (𝓞 K) := Matrix.of fun k j => x j k
    have hcols : (frrR08Cols fun j => (v j : Fin r → K)) = F * X.map (algebraMap (𝓞 K) K) := by
      ext k j
      simp only [frrR08Cols, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, X]
      rw [hxv j]; simp [Matrix.mulVec, dotProduct]
    rw [SetLike.mem_coe, FractionalIdeal.mem_coe, FractionalIdeal.mem_singleton_mul, hcols,
      Matrix.det_mul]
    exact ⟨_, (FractionalIdeal.mem_coeIdeal _).mpr ⟨X.det, frrR08_det_mem_prod J X
      (fun k j => hx j k), rfl⟩, by rw [RingHom.map_det]; rfl⟩
  · intro y hy
    rw [FractionalIdeal.mem_coe, FractionalIdeal.mem_singleton_mul] at hy
    obtain ⟨_, hz0, rfl⟩ := hy
    obtain ⟨z, hz, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hz0
    let φ : 𝓞 K →ₗ[𝓞 K] K := LinearMap.toSpanSingleton (𝓞 K) K F.det
    suffices h : (∏ i, J i : Ideal (𝓞 K)) ≤ (frrR08DetSpan M).comap φ by
      have := h hz
      simpa [φ, Algebra.smul_def, mul_comm] using this
    have hprod : (∏ i, J i : Ideal (𝓞 K)) =
        Submodule.span (𝓞 K) (∏ i, ((J i : Ideal (𝓞 K)) : Set (𝓞 K))) := by
      rw [← Submodule.prod_span]
      simp only [Submodule.span_eq]
    rw [hprod, Submodule.span_le]
    intro w hw
    obtain ⟨g, hg, rfl⟩ := (Set.mem_finset_prod _ _ _).mp hw
    have hgJ : ∀ i, g i ∈ J i := fun i => hg (Finset.mem_univ i)
    have hvmem : ∀ j, F *ᵥ Pi.single j (algebraMap (𝓞 K) K (g j)) ∈ M := fun j =>
      (hM _).mpr ⟨Pi.single j (g j), fun i => by
        by_cases h : i = j
        · subst h; simpa using hgJ i
        · simp [h], by
        congr 1; ext i; by_cases h : i = j
        · subst h; simp
        · simp [h]⟩
    let v : Fin r → M := fun j => ⟨_, hvmem j⟩
    have hcols : (frrR08Cols fun j => (v j : Fin r → K)) =
        F * Matrix.diagonal fun i => algebraMap (𝓞 K) K (g i) := by
      ext k j
      simp [frrR08Cols, v, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.mul_diagonal]
    refine Submodule.subset_span ⟨v, ?_⟩
    rw [hcols, Matrix.det_mul, Matrix.det_diagonal]
    simp [φ, Algebra.smul_def, map_prod, mul_comm]

theorem frrR08DetIdeal_eq_of_frame (J : Fin r → Ideal (𝓞 K)) (F : Matrix (Fin r) (Fin r) K)
    (hM : ∀ v, v ∈ M ↔ ∃ x : Fin r → 𝓞 K, (∀ i, x i ∈ J i) ∧
      v = F *ᵥ fun i => algebraMap (𝓞 K) K (x i)) :
    frrR08DetIdeal M = FractionalIdeal.spanSingleton (𝓞 K)⁰ F.det *
      ((∏ i, J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
  have h := frrR08DetSpan_eq_of_frame M J F hM
  have hf : IsFractional (𝓞 K)⁰ (frrR08DetSpan M) := by
    rw [h]; exact FractionalIdeal.isFractional _
  rw [frrR08DetIdeal, dif_pos hf]
  apply FractionalIdeal.coeToSubmodule_injective
  exact h

/-- `N(det M) = |N_{K/ℚ}(det F)| · Π N(J_i)` in a Steinitz frame. -/
theorem frrR08DetIdeal_absNorm_of_frame (J : Fin r → Ideal (𝓞 K)) (F : Matrix (Fin r) (Fin r) K)
    (hM : ∀ v, v ∈ M ↔ ∃ x : Fin r → 𝓞 K, (∀ i, x i ∈ J i) ∧
      v = F *ᵥ fun i => algebraMap (𝓞 K) K (x i)) :
    ((FractionalIdeal.absNorm (frrR08DetIdeal M) : ℚ) : ℝ) =
      |((Algebra.norm ℚ F.det : ℚ) : ℝ)| * ∏ i, (Ideal.absNorm (J i) : ℝ) := by
  rw [frrR08DetIdeal_eq_of_frame M J F hM, map_mul, FractionalIdeal.absNorm_span_singleton,
    FractionalIdeal.coeIdeal_absNorm, map_prod]
  push_cast
  rfl

end ArithCoh.Deligne.FRR
