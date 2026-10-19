import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointCanonicalNaturality
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointTwoInsertionMapEquations

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Archimedean.ComplexPointInsertion

/-- Equality of the two outer arrows suffices; proof witnesses are irrelevant. -/
theorem imageFiveTermInsertion_congr_outer_arrows
    {A B Q D E : Type*}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup Q] [Module ℂ Q] [FiniteDimensional ℂ Q]
    [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (f f' : A →ₗ[ℂ] B) (q : B →ₗ[ℂ] Q) (δ : Q →ₗ[ℂ] D)
    (h h' : D →ₗ[ℂ] E)
    (hf : Function.Injective f) (hf' : Function.Injective f')
    (hfq : Function.Exact f q) (hfq' : Function.Exact f' q)
    (hqδ : Function.Exact q δ)
    (hδh : Function.Exact δ h) (hδh' : Function.Exact δ h')
    (hh : Function.Surjective h) (hh' : Function.Surjective h')
    (ef : f = f') (eh : h = h') :
    imageFiveTermInsertion f q δ h hf hfq hqδ hδh hh =
      imageFiveTermInsertion f' q δ h' hf' hfq' hqδ hδh' hh' := by
  subst f'
  subst h'
  rfl

namespace CanonicalTotalInsertionNormalization
open PointPair
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0})]
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  [EnoughInjectives (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  (p q : ComplexRationalPoint C σ) (N : (complexFibre C σ).Modules)
  (hN : LocallyRankOne N) (hMq : LocallyRankOne (middle C σ q N))
  [FiniteDimensional ℂ (pointH C σ N 0)] [FiniteDimensional ℂ (pointH C σ N 1)]

/-- Original total maps on the five canonical pointH carriers. -/
def canonicalInsertion :
    (pointLambda C σ (source C σ p q N) ⊗[ℂ]
      TopExterior (pointH C σ (QT C σ p q N) 0)) ≃ₗ[ℂ] pointLambda C σ N := by
  letI := source_H0_finite C σ p q N hN hMq
  letI := source_H1_finite C σ p q N hN hMq
  letI := QT_H0_finite C σ p q N hN hMq
  exact imageFiveTermInsertion
    (A₀ := pointH C σ (source C σ p q N) 0) (B₀ := pointH C σ N 0)
    (Q := pointH C σ (QT C σ p q N) 0)
    (A₁ := pointH C σ (source C σ p q N) 1) (B₁ := pointH C σ N 1)
    (totalInclusion C σ p q N 0) (totalProjection C σ p q N 0)
    (δT C σ p q N) (totalInclusion C σ p q N 1)
    (total_zero_injective C σ p q N) (total_FG_exact C σ p q N 0)
    (total_Gδ_exact C σ p q N) (total_δF_exact C σ p q N)
    (total_one_surjective C σ p q N hN hMq)

end CanonicalTotalInsertionNormalization
end ArithCoh.Archimedean.ComplexPointInsertion
