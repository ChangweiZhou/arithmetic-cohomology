
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointTwoInsertionMapEquations
import RequestProject.Archimedean.ComplexPointInsertion.GenericTotalMapTransitivity

/-! Fixed-pair endpoint block of the fresh bounded-check variant.
The original declaration statements and assumptions are unchanged. -/


noncomputable section



open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps
open ArithCoh.TwistGeneration ArithCoh.FiniteHermitian
open scoped TensorProduct

namespace ArithCoh.Archimedean.ComplexPointInsertion.PointPair

section FixedPair

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  [hExtX : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ))
      AddCommGrpCat.{0})]
  [hExtP : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ)))
      AddCommGrpCat.{0})]
  [hInjP : EnoughInjectives
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ)))
      AddCommGrpCat.{0})]
  (p q : ComplexRationalPoint C σ) (N : (complexFibre C σ).Modules)

attribute [local instance] pointClosed

include hExtP hInjP in
/-- Fixed-pair original point-insertion transitivity. The only block crossing
is the first connecting image against the second evaluation image. -/
@[irreducible] def canonicalImageInsertion_raw
    (hN : LocallyRankOne N) (hM : LocallyRankOne (middle C σ q N))
    [FiniteDimensional ℂ (pointH C σ N 0)]
    [FiniteDimensional ℂ (pointH C σ N 1)]
    [FiniteDimensional ℂ (pointH C σ (middle C σ q N) 0)]
    [FiniteDimensional ℂ (pointH C σ (middle C σ q N) 1)]
    [FiniteDimensional ℂ (pointH C σ (source C σ p q N) 0)]
    [FiniteDimensional ℂ (pointH C σ (source C σ p q N) 1)]
    [FiniteDimensional ℂ (pointH C σ (Q1 C σ p q N) 0)]
    [FiniteDimensional ℂ (pointH C σ (Q2 C σ q N) 0)]
    [FiniteDimensional ℂ (pointH C σ (QT C σ p q N) 0)]
    (z : pointLambda C σ (source C σ p q N))
    (u : TopExterior (pointH C σ (Q1 C σ p q N) 0))
    (v : TopExterior (pointH C σ (Q2 C σ q N) 0)) :=
  @finiteImageInsertion_transitivity_total_maps
      (pointH C σ (source C σ p q N) 0) (pointH C σ (middle C σ q N) 0) (pointH C σ (N) 0) (pointH C σ (Q1 C σ p q N) 0) (pointH C σ (Q2 C σ q N) 0) (pointH C σ (QT C σ p q N) 0) (pointH C σ (source C σ p q N) 1) (pointH C σ (middle C σ q N) 1) (pointH C σ (N) 1)
      (inferInstance : AddCommGroup (pointH C σ (source C σ p q N) 0)) (inferInstance : Module ℂ (pointH C σ (source C σ p q N) 0))
      (inferInstance : FiniteDimensional ℂ (pointH C σ (source C σ p q N) 0))
      (inferInstance : AddCommGroup (pointH C σ (middle C σ q N) 0)) (inferInstance : Module ℂ (pointH C σ (middle C σ q N) 0))
      (inferInstance : FiniteDimensional ℂ (pointH C σ (middle C σ q N) 0))
      (inferInstance : AddCommGroup (pointH C σ (N) 0)) (inferInstance : Module ℂ (pointH C σ (N) 0))
      (inferInstance : FiniteDimensional ℂ (pointH C σ (N) 0))
      (inferInstance : AddCommGroup (pointH C σ (Q1 C σ p q N) 0)) (inferInstance : Module ℂ (pointH C σ (Q1 C σ p q N) 0))
      (inferInstance : FiniteDimensional ℂ (pointH C σ (Q1 C σ p q N) 0))
      (inferInstance : AddCommGroup (pointH C σ (Q2 C σ q N) 0)) (inferInstance : Module ℂ (pointH C σ (Q2 C σ q N) 0))
      (inferInstance : FiniteDimensional ℂ (pointH C σ (Q2 C σ q N) 0))
      (inferInstance : AddCommGroup (pointH C σ (QT C σ p q N) 0)) (inferInstance : Module ℂ (pointH C σ (QT C σ p q N) 0))
      (inferInstance : FiniteDimensional ℂ (pointH C σ (QT C σ p q N) 0))
      (inferInstance : AddCommGroup (pointH C σ (source C σ p q N) 1)) (inferInstance : Module ℂ (pointH C σ (source C σ p q N) 1))
      (inferInstance : FiniteDimensional ℂ (pointH C σ (source C σ p q N) 1))
      (inferInstance : AddCommGroup (pointH C σ (middle C σ q N) 1)) (inferInstance : Module ℂ (pointH C σ (middle C σ q N) 1))
      (inferInstance : FiniteDimensional ℂ (pointH C σ (middle C σ q N) 1))
      (inferInstance : AddCommGroup (pointH C σ (N) 1)) (inferInstance : Module ℂ (pointH C σ (N) 1))
      (inferInstance : FiniteDimensional ℂ (pointH C σ (N) 1))
    (totalInclusion C σ p q N 0) (totalInclusion C σ p q N 1)
    (quotientH0Row C σ p q N hN hM)
    (pointInclusion C σ p (middle C σ q N) 0) (pointInclusion C σ q N 0)
    (pointRestriction C σ p (middle C σ q N) 0) (pointRestriction C σ q N 0)
    (totalProjection C σ p q N 0)
    (pointConnecting C σ p (middle C σ q N) hM) (pointConnecting C σ q N hN)
    (δT C σ p q N)
    (pointInclusion C σ p (middle C σ q N) 1) (pointInclusion C σ q N 1)
    (pointInclusion_zero_injective C σ p (middle C σ q N) hM)
    (pointInclusion_zero_injective C σ q N hN)
    (pointInclusion_restriction_exact C σ p (middle C σ q N) hM 0)
    (pointInclusion_restriction_exact C σ q N hN 0) (total_FG_exact C σ p q N 0)
    (pointRestriction_connecting_exact C σ p (middle C σ q N) hM)
    (pointRestriction_connecting_exact C σ q N hN) (total_Gδ_exact C σ p q N)
    (pointConnecting_inclusion_exact C σ p (middle C σ q N) hM)
    (pointConnecting_inclusion_exact C σ q N hN) (total_δF_exact C σ p q N)
    (pointInclusion_one_surjective C σ p (middle C σ q N) hM)
    (pointInclusion_one_surjective C σ q N hN)
    (row_quotient_first_square C σ p q N hN hM)
    (row_quotient_second_square C σ p q N hN hM)
    (row_connecting_first_square C σ p q N hN hM)
    (row_connecting_second_square C σ p q N hN hM)
    (totalInclusion_eq_comp C σ p q N 0) (totalInclusion_eq_comp C σ p q N 1)
    (total_zero_injective C σ p q N) (total_one_surjective C σ p q N hN hM) z u v

end FixedPair
end ArithCoh.Archimedean.ComplexPointInsertion.PointPair
