module

public import RequestProject.SerreLambda.CommonCechSourceMap
public import RequestProject.SerreLambda.FiniteModelShiftedDualNaturalityAlong
public import RequestProject.SerreLambda.IntegralCoverDeterminant

/-! The finite-model lift of the original line-sheaf map lies over its actual
full Čech map, with a genuine homotopy. The smart-truncation inclusion square
is first proved strictly on the original zero and cycle terms. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex NumberField
open ArithCoh.Curves ArithCoh.PNSerre ArithCoh.PNCoh
namespace ArithCoh.SerreLambda
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) {L L' : C.X.Modules} (f : L ⟶ L')

/-- Actual sheaf-map naturality of the original smart-truncation inclusion. -/
theorem commonCechTruncationMap_inclusion :
    twoTermCochainMap (commonCechTruncationMap C f) ≫
      fullCechTruncationInclusion
        (baseAction (pnBase (𝓞 K) C.dimension) ((Scheme.Modules.pushforward C.embedding).obj L'))
        (pnSys (𝓞 K) C.dimension) =
    fullCechTruncationInclusion
        (baseAction (pnBase (𝓞 K) C.dimension) ((Scheme.Modules.pushforward C.embedding).obj L))
        (pnSys (𝓞 K) C.dimension) ≫
      (serreSheafCechFunctor (𝓞 K) C.dimension).map ((Scheme.Modules.pushforward C.embedding).map f) := by
  apply HomologicalComplex.hom_ext
  intro n
  rcases n with _ | _ | n
  · rfl
  · rfl
  · exact (isZero_zero (ModuleCat (𝓞 K))).eq_of_src _ _

variable
  (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L))
  (N : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L'))

/-- The model lift is chosen over the original line-sheaf map, rather than
reconstructed from any cohomology-group isomorphism. -/
def commonCechSourceModelMap : TwoTermHom M.d N.d :=
  modelComparisonAlong M N (commonCechTruncationMap C f)

/-- Its actual augmentation triangle in the full nonnegative Čech complex. -/
def commonCechSourceModelMap_homotopy :
    Homotopy (twoTermCochainMap (commonCechSourceModelMap C f M N) ≫ commonCechModelToFull C L' N)
      (commonCechModelToFull C L M ≫
        (serreSheafCechFunctor (𝓞 K) C.dimension).map
          ((Scheme.Modules.pushforward C.embedding).map f)) := by
  have H := (twoTermCochainHomotopy
    (modelComparisonAlong_homotopy M N (commonCechTruncationMap C f))).compRight
      (fullCechTruncationInclusion
        (baseAction (pnBase (𝓞 K) C.dimension) ((Scheme.Modules.pushforward C.embedding).obj L'))
        (pnSys (𝓞 K) C.dimension))
  simpa only [twoTermCochainMap_comp, Category.assoc, commonCechTruncationMap_inclusion,
    commonCechModelToFull, commonCechSourceModelMap] using H

/-- The same original triangle after extension to integer degrees, suitable
for comparison through the actual S3B and common-resolution augmentations. -/
def commonCechSourceModelMapZ_homotopy :
    Homotopy
      (finiteModelCochainMapAlong M N (commonCechSourceModelMap C f M N) ≫
        commonCechModelToFullZ C L' N)
      (commonCechModelToFullZ C L M ≫
        (serreSheafCechFunctorZ (𝓞 K) C.dimension).map
          ((Scheme.Modules.pushforward C.embedding).map f)) := by
  simpa only [HomologicalComplex.extendMap_comp, commonCechModelToFullZ,
    finiteModelCochainMapAlong, serreSheafCechFunctorZ, Functor.comp_map] using
      (commonCechSourceModelMap_homotopy C f M N).extend ComplexShape.embeddingUpNat

/-- The same original source-map square in the translated target degrees. -/
def commonCechSourceModelMapTranslated_homotopy (c : ℤ) :
    Homotopy
      (HomologicalComplex.extendMap (twoTermCochainMap (commonCechSourceModelMap C f M N))
        (ComplexShape.embeddingUpIntGE c) ≫
        HomologicalComplex.extendMap (commonCechModelToFull C L' N)
          (ComplexShape.embeddingUpIntGE c))
      (HomologicalComplex.extendMap (commonCechModelToFull C L M)
          (ComplexShape.embeddingUpIntGE c) ≫
        HomologicalComplex.extendMap
          ((serreSheafCechFunctor (𝓞 K) C.dimension).map
            ((Scheme.Modules.pushforward C.embedding).map f))
          (ComplexShape.embeddingUpIntGE c)) := by
  simpa only [HomologicalComplex.extendMap_comp] using
    (commonCechSourceModelMap_homotopy C f M N).extend (ComplexShape.embeddingUpIntGE c)

end ArithCoh.SerreLambda
