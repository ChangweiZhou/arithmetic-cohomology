import RequestProject.Archimedean.ConormalTensorAdjunction
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! The tensor adjunction has the literal lift formula, is independent of
auxiliary splitting and quotient-basis choices, and its exterior degree
agrees with any actual ambient finite basis over a nontrivial ring. -/

noncomputable section
open scoped TensorProduct
namespace ArithCoh.Archimedean
variable {R N M Q : Type*} [CommRing R]
  [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M]
  [AddCommGroup Q] [Module R Q] {n d : ℕ}
  (f : N →ₗ[R] M) (b : Module.Basis (Fin n) R N)
  (g : M →ₗ[R] Q) (hExact : Function.Exact f g) (hg : Function.Surjective g)
  (q : Module.Basis (Fin 1) R Q) (e : M ≃ₗ[R] N × Q)
  (hf : ∀ x, e (f x) = (x, 0)) (he : ∀ x, g x = (e x).2)

 theorem conormalTensorAdjunction_lift
    (φ : Module.Dual R (ExteriorAlgebra.exteriorPower R n N)) (x : M) :
    conormalTensorAdjunction f b g hExact hg q e hf he
      (φ ⊗ₜ[R] exteriorPower.ιMulti R (n + 1) (Fin.snoc (fun j => f (b j)) x)) =
      φ (exteriorPower.ιMulti R n b) • g x := by
  rw [conormalTensorAdjunction_tmul,
    ← conormalWedgeEquiv_apply f b g hExact hg q e hf he x,
    LinearEquiv.symm_apply_apply]

 theorem conormalTensorAdjunction_auxiliary_independent
    (q' : Module.Basis (Fin 1) R Q) (e' : M ≃ₗ[R] N × Q)
    (hf' : ∀ x, e' (f x) = (x, 0)) (he' : ∀ x, g x = (e' x).2) :
    conormalTensorAdjunction f b g hExact hg q e hf he =
      conormalTensorAdjunction f b g hExact hg q' e' hf' he' := rfl

include b q e in
 theorem conormalAdaptedBasis_card [Nontrivial R]
    (a : Module.Basis (Fin d) R M) : n + 1 = d := by
  have h := (Module.finrank_eq_card_basis (conormalAdaptedBasis b q e)).symm.trans
    (Module.finrank_eq_card_basis a)
  simpa only [Fintype.card_fin] using h

end ArithCoh.Archimedean
