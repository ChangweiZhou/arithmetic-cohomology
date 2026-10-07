module

public import RequestProject.SerreLambda.CommonTwistSerreRoof
public import RequestProject.SerreLambda.SerreCechSingleNaturality
public import RequestProject.SerreLambda.ArithmeticSerreSourceModelMaps

/-! The actual common geometric roof is contravariantly natural in the
original line-sheaf map. Its projection square is the proved top-homology
square transported through the original single-row Čech normalization. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory HomologicalComplex NumberField
open ArithCoh.Projective ArithCoh.PNSerre ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.SerreLambda
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (L L' : C.X.Modules) (hL : LocallyRankOne L) (hL' : LocallyRankOne L') (f : L ⟶ L')
section Presented
variable [((Scheme.Modules.pushforward C.embedding).obj L).IsFinitePresentation]
  [((Scheme.Modules.pushforward C.embedding).obj L').IsFinitePresentation]
include hL hL'

/-- The actual right common roof lies over the original contravariant target
map on translated full Čech complexes, with no extra normalization scalar. -/
theorem arithmeticCommonTwistSerreRoofRight_right :
    serreCechTotalMap (𝓞 K) C.dimension
        (arithmeticCommonTwistSerreTruncationRight C L L' hL hL' f) ≫
      arithmeticCommonTwistSerreRoofRight C L L' hL hL' f =
    s3bSerreGeometricRoofRight C L' hL' ≫
      arithmeticSerreTranslatedTargetMap C L L' hL hL' f := by
  unfold arithmeticCommonTwistSerreRoofRight s3bSerreGeometricRoofRight
    arithmeticSerreTranslatedTargetMap
  change (serreCechTotalFunctor (𝓞 K) C.dimension).map _ ≫
    ((serreCechTotalFunctor (𝓞 K) C.dimension).map _ ≫ _) = _
  rw [← Category.assoc, ← Functor.map_comp, arithmeticCommonTwistSerreToSingle_right,
    Functor.map_comp, Category.assoc]
  have H := serreCechSingleIso_naturality (𝓞 K) C.dimension
    ((Scheme.Modules.pushforward C.embedding).map (arithmeticSerreTargetMap C hL hL' f))
    (C.codimension : ℤ)
  simpa only [serreCechTotalMap, Category.assoc] using
    congrArg (fun u => (serreCechTotalFunctor (𝓞 K) C.dimension).map
      (s3bSerreTruncationToSingle C L' hL') ≫ u) H

end Presented
end ArithCoh.SerreLambda
