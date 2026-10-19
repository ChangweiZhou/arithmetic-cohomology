import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointTotalSwapData
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.DRR.Divisor
open ArithCoh.TwistGeneration
namespace ArithCoh.Archimedean.ComplexPointInsertion.ActualTotalArrowSquares
open PointPair ActualSwapCohomology ComplexPointTotalSwapNaturality
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0})]
  (p q : ComplexRationalPoint C σ) (hne : p ≠ q) (N : (complexFibre C σ).Modules)

/-- The original total inclusion square in every cohomological degree. -/
theorem inclusion_square (j : ℕ) :
    (cohomologyEquiv (pairBase C σ) (A := N) (B := N)
      (ShortComplex.π₂.mapIso (originalSequenceSwap C σ p q N hne)) j).toLinearMap.comp
        (totalInclusion C σ p q N j) =
      (totalInclusion C σ q p N j).comp
        (cohomologyEquiv (pairBase C σ)
          (A := source C σ p q N) (B := source C σ q p N)
          (ShortComplex.π₁.mapIso (originalSequenceSwap C σ p q N hne)) j).toLinearMap := by
  let s := originalSequenceSwap C σ p q N hne
  change (cohomologyLinearMap (pairBase C σ) s.hom.τ₂ j).comp
      (cohomologyLinearMap (pairBase C σ) (ST C σ p q N).f j) =
    (cohomologyLinearMap (pairBase C σ) (ST C σ q p N).f j).comp
      (cohomologyLinearMap (pairBase C σ) s.hom.τ₁ j)
  rw [← map_comp, ← map_comp, s.hom.comm₁₂]

/-- The original total projection square in every cohomological degree. -/
theorem projection_square (j : ℕ) :
    (cohomologyEquiv (pairBase C σ)
      (A := QT C σ p q N) (B := QT C σ q p N)
      (ShortComplex.π₃.mapIso (originalSequenceSwap C σ p q N hne)) j).toLinearMap.comp
        (totalProjection C σ p q N j) =
      (totalProjection C σ q p N j).comp
        (cohomologyEquiv (pairBase C σ) (A := N) (B := N)
          (ShortComplex.π₂.mapIso (originalSequenceSwap C σ p q N hne)) j).toLinearMap := by
  let s := originalSequenceSwap C σ p q N hne
  change (cohomologyLinearMap (pairBase C σ) s.hom.τ₃ j).comp
      (cohomologyLinearMap (pairBase C σ) (ST C σ p q N).g j) =
    (cohomologyLinearMap (pairBase C σ) (ST C σ q p N).g j).comp
      (cohomologyLinearMap (pairBase C σ) s.hom.τ₂ j)
  rw [← map_comp, ← map_comp, s.hom.comm₂₃]

end ArithCoh.Archimedean.ComplexPointInsertion.ActualTotalArrowSquares
