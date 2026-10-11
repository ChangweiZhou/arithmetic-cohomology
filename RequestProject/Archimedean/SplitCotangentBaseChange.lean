import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.Algebra.Exact

/-! Base change preserves the literal maps of a split cotangent sequence.
The constructed product equivalence identifies the base-changed injection
and quotient, and supplies their exactness and surjectivity. -/

noncomputable section
open scoped TensorProduct
namespace ArithCoh.Archimedean
variable {R S N M Q : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M]
  [AddCommGroup Q] [Module R Q]

 def splitCotangentBaseChange (e : M ≃ₗ[R] N × Q) :
    S ⊗[R] M ≃ₗ[S] (S ⊗[R] N) × (S ⊗[R] Q) :=
  (e.baseChange R S M (N × Q)).trans (TensorProduct.prodRight R S S N Q)

 theorem splitCotangentBaseChange_tmul (e : M ≃ₗ[R] N × Q) (s : S) (m : M) :
    splitCotangentBaseChange e (s ⊗ₜ[R] m) =
      (s ⊗ₜ[R] (e m).1, s ⊗ₜ[R] (e m).2) := rfl

variable (f : N →ₗ[R] M) (g : M →ₗ[R] Q) (e : M ≃ₗ[R] N × Q)
  (hf : ∀ x, e (f x) = (x, 0)) (he : ∀ x, g x = (e x).2)

include hf in
 theorem splitCotangentBaseChange_injection (x : S ⊗[R] N) :
    splitCotangentBaseChange e (f.baseChange S x) = (x, 0) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]; rfl
  | tmul s x =>
    rw [LinearMap.baseChange_tmul, splitCotangentBaseChange_tmul, hf]
    simp only [TensorProduct.tmul_zero]
  | add x y hx hy => simp [map_add, hx, hy]

include he in
 theorem splitCotangentBaseChange_quotient (x : S ⊗[R] M) :
    g.baseChange S x = (splitCotangentBaseChange e x).2 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s x => rw [LinearMap.baseChange_tmul, splitCotangentBaseChange_tmul, he]
  | add x y hx hy => simp [map_add, hx, hy]

include hf he in
 theorem splitCotangentBaseChange_exact :
    Function.Exact (f.baseChange S) (g.baseChange S) := by
  intro x
  constructor
  · intro hx
    refine ⟨(splitCotangentBaseChange e x).1, ?_⟩
    apply (splitCotangentBaseChange e).injective
    rw [splitCotangentBaseChange_injection f e hf]
    have h : (splitCotangentBaseChange e x).2 = 0 :=
      (splitCotangentBaseChange_quotient g e he x).symm.trans hx
    exact Prod.ext rfl h.symm
  · rintro ⟨y, rfl⟩
    rw [splitCotangentBaseChange_quotient g e he,
      splitCotangentBaseChange_injection f e hf]

include he in
 theorem splitCotangentBaseChange_surjective : Function.Surjective (g.baseChange S) := by
  intro y
  refine ⟨(splitCotangentBaseChange e).symm (0, y), ?_⟩
  rw [splitCotangentBaseChange_quotient g e he, LinearEquiv.apply_symm_apply]

end ArithCoh.Archimedean
