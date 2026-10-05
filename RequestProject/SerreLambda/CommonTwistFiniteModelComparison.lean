module

public import RequestProject.SerreLambda.CommonTwistTotalQuasiIso
public import RequestProject.SerreLambda.CommonCechSourceModelHomotopy
public import RequestProject.SerreLambda.ArithmeticSerreModelGeometry

/-! The actual finite model of the source lifts to the source-specific common
twist resolution over its original Čech augmentation. The strict left and
right comparisons are identified, by K-projective uniqueness, with the
original S3B source lift and the original sheaf-map finite-model lift. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory HomologicalComplex NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.PNSerre
namespace ArithCoh.SerreLambda
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (L L' : C.X.Modules) (hL : LocallyRankOne L) (hL' : LocallyRankOne L') (f : L ⟶ L')
section Presented
variable [((Scheme.Modules.pushforward C.embedding).obj L).IsFinitePresentation]
include hL
variable [((Scheme.Modules.pushforward C.embedding).obj L').IsFinitePresentation]
include hL'

local instance commonTwistFiniteModelComparison_closedImmersion :
    IsClosedImmersion C.embedding := C.closed

variable
  (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C.toProjectiveFlatRelativeCurve L))
  (M' : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C.toProjectiveFlatRelativeCurve L'))

/-- The actual common Laurent total for this original source sheaf map. -/
abbrev arithmeticCommonTwistTotal (hL : LocallyRankOne L)
    (hL' : LocallyRankOne L') (f : L ⟶ L') :=
  commonTwistTotalCech (𝓞 K) C.dimension
    ((Scheme.Modules.pushforward C.embedding).obj L)
    ((Scheme.Modules.pushforward C.embedding).obj L')
    ((Scheme.Modules.pushforward C.embedding).map f)
    (by have h := C.codimension_add_one; omega)

/-- The common lift is constructed over the original source-model Čech map. -/
theorem arithmeticCommonTwistModelLift_exists :
    ∃ a : finiteProjectiveModelComplex M ⟶ arithmeticCommonTwistTotal C L L' hL hL' f,
      Nonempty (Homotopy
        (a ≫ commonTwistAugmentationCech (𝓞 K) C.dimension
          ((Scheme.Modules.pushforward C.embedding).obj L)
          ((Scheme.Modules.pushforward C.embedding).obj L')
          ((Scheme.Modules.pushforward C.embedding).map f)
          (by have h := C.codimension_add_one; omega))
        (commonCechModelToFullZ C.toProjectiveFlatRelativeCurve L M)) ∧ QuasiIso a := by
  letI : CochainComplex.IsKProjective
      ((twoTermCochain M.d).extend ComplexShape.embeddingUpNat) :=
    finiteProjectiveModelComplex_isKProjective M
  exact serreKProjectiveLift_exists
    (P := (twoTermCochain M.d).extend ComplexShape.embeddingUpNat) _
    (commonTwistAugmentationCech_quasiIso (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L)
      ((Scheme.Modules.pushforward C.embedding).obj L')
      ((Scheme.Modules.pushforward C.embedding).map f)
      (by have h := C.codimension_add_one; omega))
    (commonCechModelToFullZ C.toProjectiveFlatRelativeCurve L M)
    (commonCechModelToFullZ_quasiIso C.toProjectiveFlatRelativeCurve L hL M)

def arithmeticCommonTwistModelLift :
    finiteProjectiveModelComplex M ⟶ arithmeticCommonTwistTotal C L L' hL hL' f :=
  (arithmeticCommonTwistModelLift_exists C L L' hL hL' f M).choose

def arithmeticCommonTwistModelLift_homotopy :
    Homotopy
      (arithmeticCommonTwistModelLift C L L' hL hL' f M ≫
        commonTwistAugmentationCech (𝓞 K) C.dimension
          ((Scheme.Modules.pushforward C.embedding).obj L)
          ((Scheme.Modules.pushforward C.embedding).obj L')
          ((Scheme.Modules.pushforward C.embedding).map f)
          (by have h := C.codimension_add_one; omega))
      (commonCechModelToFullZ C.toProjectiveFlatRelativeCurve L M) :=
  (arithmeticCommonTwistModelLift_exists C L L' hL hL' f M).choose_spec.1.some

theorem arithmeticCommonTwistModelLift_quasiIso :
    QuasiIso (arithmeticCommonTwistModelLift C L L' hL hL' f M) :=
  (arithmeticCommonTwistModelLift_exists C L L' hL hL' f M).choose_spec.2

/-- Dualizing this actual comparison is legitimate: both complexes are
proved K-projective, while no dual exactness of Čech itself is asserted. -/
theorem arithmeticCommonTwistModelLift_dual_quasiIso :
    QuasiIso (dualCxMap (N := (C.dimension : ℤ))
      (arithmeticCommonTwistModelLift C L L' hL hL' f M)) := by
  letI := finiteProjectiveModelComplex_isKProjective M
  letI := commonTwistTotalCech_kProjective (𝓞 K) C.dimension
    ((Scheme.Modules.pushforward C.embedding).obj L)
    ((Scheme.Modules.pushforward C.embedding).obj L')
    ((Scheme.Modules.pushforward C.embedding).map f)
    (by have h := C.codimension_add_one; omega)
  letI := arithmeticCommonTwistModelLift_quasiIso C L L' hL hL' f M
  exact dualCxMap_quasiIso (arithmeticCommonTwistModelLift C L L' hL hL' f M) C.dimension

/-- The original source S3B lift is the left common comparison, up to the
actual homotopy over its unchanged Čech augmentation. -/
theorem arithmeticCommonTwistModelLift_left :
    Nonempty (Homotopy
      (arithmeticCommonTwistModelLift C L L' hL hL' f M ≫
        commonTwistCechLeft (𝓞 K) C.dimension
          ((Scheme.Modules.pushforward C.embedding).obj L)
          ((Scheme.Modules.pushforward C.embedding).obj L')
          ((Scheme.Modules.pushforward C.embedding).map f)
          (by have h := C.codimension_add_one; omega))
      (arithmeticS3BModelLift C L hL M)) := by
  letI : CochainComplex.IsKProjective
      ((twoTermCochain M.d).extend ComplexShape.embeddingUpNat) :=
    finiteProjectiveModelComplex_isKProjective M
  apply serreKProjectiveLift_homotopy
    (P := (twoTermCochain M.d).extend ComplexShape.embeddingUpNat)
    (s3bAugmentation (𝓞 K) C.dimension (arithmeticSerrePushforward C.toProjectiveFlatRelativeCurve L hL)
      (by have h := C.codimension_add_one; omega))
    (s3bAugmentation_quasiIso (𝓞 K) C.dimension
      (arithmeticSerrePushforward C.toProjectiveFlatRelativeCurve L hL)
      (by have h := C.codimension_add_one; omega))
    (commonCechModelToFullZ C.toProjectiveFlatRelativeCurve L M)
  · simpa only [Category.assoc, commonTwistAugmentationCech] using
      arithmeticCommonTwistModelLift_homotopy C L L' hL hL' f M
  · exact arithmeticS3BModelLift_homotopy C L hL M

/-- The right common comparison is the original finite-model source map
followed by the independently built target S3B lift. The original sheaf map
need not be invertible for this homotopy. -/
theorem arithmeticCommonTwistModelLift_right :
    Nonempty (Homotopy
      (arithmeticCommonTwistModelLift C L L' hL hL' f M ≫
        commonTwistCechRight (𝓞 K) C.dimension
          ((Scheme.Modules.pushforward C.embedding).obj L)
          ((Scheme.Modules.pushforward C.embedding).obj L')
          ((Scheme.Modules.pushforward C.embedding).map f)
          (by have h := C.codimension_add_one; omega))
      (finiteModelCochainMapAlong M M'
          (commonCechSourceModelMap C.toProjectiveFlatRelativeCurve f M M') ≫
        arithmeticS3BModelLift C L' hL' M')) := by
  letI : CochainComplex.IsKProjective
      ((twoTermCochain M.d).extend ComplexShape.embeddingUpNat) :=
    finiteProjectiveModelComplex_isKProjective M
  apply serreKProjectiveLift_homotopy
    (P := (twoTermCochain M.d).extend ComplexShape.embeddingUpNat)
    (s3bAugmentation (𝓞 K) C.dimension (arithmeticSerrePushforward C.toProjectiveFlatRelativeCurve L' hL')
      (by have h := C.codimension_add_one; omega))
    (s3bAugmentation_quasiIso (𝓞 K) C.dimension
      (arithmeticSerrePushforward C.toProjectiveFlatRelativeCurve L' hL')
      (by have h := C.codimension_add_one; omega))
    (commonCechModelToFullZ C.toProjectiveFlatRelativeCurve L M ≫
      (serreSheafCechFunctorZ (𝓞 K) C.dimension).map ((Scheme.Modules.pushforward C.embedding).map f))
  · simpa only [Category.assoc, arithmeticSerrePushforward,
      commonTwistCechRight_augmentation_triangle] using
      (arithmeticCommonTwistModelLift_homotopy C L L' hL hL' f M).compRight
        ((serreSheafCechFunctorZ (𝓞 K) C.dimension).map ((Scheme.Modules.pushforward C.embedding).map f))
  · have H := (arithmeticS3BModelLift_homotopy C L' hL' M').compLeft
      (finiteModelCochainMapAlong M M'
        (commonCechSourceModelMap C.toProjectiveFlatRelativeCurve f M M'))
    simpa only [Category.assoc] using
      H.trans (commonCechSourceModelMapZ_homotopy C.toProjectiveFlatRelativeCurve f M M')

end Presented
end ArithCoh.SerreLambda
