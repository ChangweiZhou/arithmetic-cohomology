module

public import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointTwoInsertionImageNormalization

/-! Fixed-pair endpoint block of the fresh bounded-check variant.
The original declaration statements and assumptions are unchanged. -/

@[expose] public section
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
theorem totalInsertion_eq_formula (hN : LocallyRankOne N) (hM : LocallyRankOne (middle C σ q N))
    [FiniteDimensional ℂ (pointH C σ N 0)]
    [FiniteDimensional ℂ (pointH C σ N 1)]
    [FiniteDimensional ℂ (pointH C σ (source C σ p q N) 0)]
    [FiniteDimensional ℂ (pointH C σ (source C σ p q N) 1)]
    [FiniteDimensional ℂ (pointH C σ (QT C σ p q N) 0)] :
    totalInsertion C σ p q N hN hM =
      imageFiveTermInsertion
        (A₀ := pointH C σ (source C σ p q N) 0)
        (B₀ := pointH C σ N 0)
        (Q := pointH C σ (QT C σ p q N) 0)
        (A₁ := pointH C σ (source C σ p q N) 1)
        (B₁ := pointH C σ N 1)
    ((pointInclusion C σ q N 0).comp (pointInclusion C σ p (middle C σ q N) 0))
    (totalProjection C σ p q N 0) (δT C σ p q N)
    ((pointInclusion C σ q N 1).comp (pointInclusion C σ p (middle C σ q N) 1))
    ((pointInclusion_zero_injective C σ q N hN).comp
      (pointInclusion_zero_injective C σ p (middle C σ q N) hM))
    (total_composite_FG_exact C σ p q N) (total_Gδ_exact C σ p q N)
    (total_composite_δF_exact C σ p q N)
    ((pointInclusion_one_surjective C σ q N hN).comp
      (pointInclusion_one_surjective C σ p (middle C σ q N) hM)) := by
  rfl

include hExtP hInjP in
theorem quotientExterior_eq_formula
    (hN : LocallyRankOne N) (hM : LocallyRankOne (middle C σ q N))
    [FiniteDimensional ℂ (pointH C σ (Q1 C σ p q N) 0)]
    [FiniteDimensional ℂ (pointH C σ (Q2 C σ q N) 0)]
    [FiniteDimensional ℂ (pointH C σ (QT C σ p q N) 0)] :
    quotientExterior C σ p q N hN hM = rowExterior
      (A := pointH C σ (Q1 C σ p q N) 0)
      (B := pointH C σ (QT C σ p q N) 0)
      (C := pointH C σ (Q2 C σ q N) 0) (quotientH0Row C σ p q N hN hM) := by
  rfl

include hExtP hInjP in
theorem pointImageInsertion_eq_formula (hN : LocallyRankOne N)
    [FiniteDimensional ℂ (pointH C σ (twistDown p.val N) 0)]
    [FiniteDimensional ℂ (pointH C σ (twistDown p.val N) 1)]
    [FiniteDimensional ℂ (pointH C σ N 0)]
    [FiniteDimensional ℂ (pointH C σ N 1)]
    [FiniteDimensional ℂ (pointH C σ (restrictQuot p.val N) 0)] :
    pointImageInsertion C σ p N hN =
      imageFiveTermInsertion
        (A₀ := pointH C σ (twistDown p.val N) 0)
        (B₀ := pointH C σ N 0)
        (Q := pointH C σ (restrictQuot p.val N) 0)
        (A₁ := pointH C σ (twistDown p.val N) 1)
        (B₁ := pointH C σ N 1)
        (pointInclusion C σ p N 0)
        (pointRestriction C σ p N 0) (pointConnecting C σ p N hN)
        (pointInclusion C σ p N 1)
        (pointInclusion_zero_injective C σ p N hN)
        (pointInclusion_restriction_exact C σ p N hN 0)
        (pointRestriction_connecting_exact C σ p N hN)
        (pointConnecting_inclusion_exact C σ p N hN)
        (pointInclusion_one_surjective C σ p N hN) := by
  rfl

end FixedPair
end ArithCoh.Archimedean.ComplexPointInsertion.PointPair
