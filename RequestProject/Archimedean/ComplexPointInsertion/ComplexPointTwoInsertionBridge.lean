module

public import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointTwoInsertionSetup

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
theorem pointInsertion_eq_image (hN : LocallyRankOne N)
    [FiniteDimensional ℂ (pointH C σ (twistDown p.val N) 0)]
    [FiniteDimensional ℂ (pointH C σ (twistDown p.val N) 1)]
    [FiniteDimensional ℂ (pointH C σ N 0)]
    [FiniteDimensional ℂ (pointH C σ N 1)]
    [FiniteDimensional ℂ (pointH C σ (restrictQuot p.val N) 0)] :
    complexPointCohomologyInsertion C σ p N hN =
      imageFiveTermInsertion (pointInclusion C σ p N 0)
        (pointRestriction C σ p N 0) (pointConnecting C σ p N hN)
        (pointInclusion C σ p N 1)
        (pointInclusion_zero_injective C σ p N hN)
        (pointInclusion_restriction_exact C σ p N hN 0)
        (pointRestriction_connecting_exact C σ p N hN)
        (pointConnecting_inclusion_exact C σ p N hN)
        (pointInclusion_one_surjective C σ p N hN) := by
  unfold complexPointCohomologyInsertion imageFiveTermInsertion
  rfl

end FixedPair
end ArithCoh.Archimedean.ComplexPointInsertion.PointPair
