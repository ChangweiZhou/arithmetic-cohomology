import Mathlib.RingTheory.Extension.Cotangent.Basic

/-! Linear maps out of an actual cotangent space are determined by the
original structural differentials. -/

noncomputable section
open scoped TensorProduct
namespace ArithCoh.Archimedean
variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
  (P : Algebra.Extension.{0} k A)
  {M : Type} [AddCommGroup M] [Module A M]

theorem extensionCotangentSpace_hom_ext (f g : P.CotangentSpace →ₗ[A] M)
    (h : ∀ a : P.Ring,
      f ((1 : A) ⊗ₜ[P.Ring] KaehlerDifferential.D k P.Ring a) =
      g ((1 : A) ⊗ₜ[P.Ring] KaehlerDifferential.D k P.Ring a)) : f = g := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b y =>
    suffices ∀ b : A, f (b ⊗ₜ[P.Ring] y) = g (b ⊗ₜ[P.Ring] y) from this b
    have hy : y ∈ Submodule.span P.Ring
        (Set.range (KaehlerDifferential.D k P.Ring)) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    refine Submodule.span_induction
      (p := fun y _ => ∀ b : A, f (b ⊗ₜ[P.Ring] y) = g (b ⊗ₜ[P.Ring] y))
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨a, rfl⟩ b
      calc
        f (b ⊗ₜ[P.Ring] KaehlerDifferential.D k P.Ring a) =
            b • f ((1 : A) ⊗ₜ[P.Ring] KaehlerDifferential.D k P.Ring a) := by
          rw [← map_smul]
          simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        _ = b • g ((1 : A) ⊗ₜ[P.Ring] KaehlerDifferential.D k P.Ring a) :=
          congrArg (fun x => b • x) (h a)
        _ = g (b ⊗ₜ[P.Ring] KaehlerDifferential.D k P.Ring a) := by
          rw [← map_smul]
          simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    · intro b
      simp only [TensorProduct.tmul_zero, map_zero]
    · intro x y _ _ hx hy b
      simp only [TensorProduct.tmul_add, map_add, hx b, hy b]
    · intro a y _ hy b
      rw [← TensorProduct.smul_tmul]
      exact hy (a • b)

end ArithCoh.Archimedean
