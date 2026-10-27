import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Maps that become isomorphisms modulo an ideal

General infrastructure. Let `φ : N' → N` and `ψ : N → N'` be `R`-linear with `ψ ∘ φ = g •` and
`φ ∘ ψ = g •`, where `1 − g ∈ I`. Then `(R/I) ⊗ φ` is bijective (`baseChange_bijective_mod`), with
inverse `(R/I) ⊗ ψ`.

Typical use: `N' ⊂ N` agree away from a closed set disjoint from `V(I)`. Then `g ≡ 1 mod I` kills
the difference, so `N'|_{V(I)} ≅ N|_{V(I)}`.
-/

noncomputable section

open TensorProduct

namespace ArithCoh.Infrastructure

variable {R : Type*} [CommRing R] (I : Ideal R) {N N' : Type*} [AddCommGroup N] [Module R N]
  [AddCommGroup N'] [Module R N']

lemma tmul_smul_of_sub_mem {M : Type*} [AddCommGroup M] [Module R M] (g : R)
    (hg : 1 - g ∈ I) (b : R ⧸ I) (x : M) : b ⊗ₜ[R] (g • x) = b ⊗ₜ[R] x := by
  rw [← TensorProduct.smul_tmul, ← algebraMap_smul (R ⧸ I) g b, Ideal.Quotient.algebraMap_eq,
    show Ideal.Quotient.mk I g = 1 by
      rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]
      rw [← neg_mem_iff, neg_sub]; exact hg, one_smul]

/-- **`(R/I) ⊗ φ` is bijective** when `φ` is invertible up to `g ≡ 1 mod I`. -/
theorem baseChange_bijective_mod (φ : N' →ₗ[R] N) (ψ : N →ₗ[R] N') (g : R)
    (h₁ : ∀ x, ψ (φ x) = g • x) (h₂ : ∀ y, φ (ψ y) = g • y) (hg : 1 - g ∈ I) :
    Function.Bijective (LinearMap.baseChange (R ⧸ I) φ) := by
  have e₁ : ∀ x, LinearMap.baseChange (R ⧸ I) ψ (LinearMap.baseChange (R ⧸ I) φ x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b x => rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, h₁,
        tmul_smul_of_sub_mem I g hg]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have e₂ : ∀ y, LinearMap.baseChange (R ⧸ I) φ (LinearMap.baseChange (R ⧸ I) ψ y) = y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b y => rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, h₂,
        tmul_smul_of_sub_mem I g hg]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  exact ⟨Function.LeftInverse.injective e₁, Function.RightInverse.surjective e₂⟩

end ArithCoh.Infrastructure
