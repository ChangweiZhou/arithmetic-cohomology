module

public import RequestProject.SerreLambda.FiniteModelShiftedDualNaturality
public import RequestProject.SerreLambda.CommonCechFiniteModel
public import RequestProject.SerreLambda.FullCechTruncation
public import RequestProject.BaseLinear.FiniteProjectiveModelComparisonCore

/-! The S4 comparison commutes, by an actual homotopy, with each model's
original map into the full geometric Čech complex. This is the input to
K-projective uniqueness for independently chosen geometric Serre lifts. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory HomologicalComplex NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.PNSerre ArithCoh.PNCoh
namespace ArithCoh.SerreLambda
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules)
  (M N : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L))

/-- No arbitrary square is assumed: this is the actual S4 comparison's
augmentation homotopy followed by the literal smart-truncation inclusion. -/
def commonCechModelComparison_homotopy :
    Homotopy
      (twoTermCochainMap (projectiveModel_comparison M N) ≫ commonCechModelToFull C L N)
      (commonCechModelToFull C L M) := by
  have H := (twoTermCochainHomotopy (projectiveModel_comparison_spec M N).some).compRight
    (fullCechTruncationInclusion
      (baseAction (pnBase (𝓞 K) C.dimension) ((Scheme.Modules.pushforward C.embedding).obj L))
      (pnSys (𝓞 K) C.dimension))
  simpa only [twoTermCochainMap_comp, Category.assoc, commonCechModelToFull] using H

def commonCechModelComparisonZ_homotopy :
    Homotopy
      (finiteModelCochainMap M N (projectiveModel_comparison M N) ≫ commonCechModelToFullZ C L N)
      (commonCechModelToFullZ C L M) := by
  simpa only [HomologicalComplex.extendMap_comp, finiteModelCochainMap, commonCechModelToFullZ]
    using (commonCechModelComparison_homotopy C L M N).extend ComplexShape.embeddingUpNat

/-- The same original augmentation square in the translated target degrees. -/
def commonCechModelComparisonTranslated_homotopy (c : ℤ) :
    Homotopy
      (HomologicalComplex.extendMap (twoTermCochainMap (projectiveModel_comparison M N))
          (ComplexShape.embeddingUpIntGE c) ≫
        HomologicalComplex.extendMap (commonCechModelToFull C L N)
          (ComplexShape.embeddingUpIntGE c))
      (HomologicalComplex.extendMap (commonCechModelToFull C L M)
        (ComplexShape.embeddingUpIntGE c)) := by
  simpa only [HomologicalComplex.extendMap_comp]
    using (commonCechModelComparison_homotopy C L M N).extend (ComplexShape.embeddingUpIntGE c)

end ArithCoh.SerreLambda
