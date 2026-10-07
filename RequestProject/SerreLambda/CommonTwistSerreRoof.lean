module

public import RequestProject.SerreLambda.CommonTwistSerreProjection
public import RequestProject.SerreLambda.S3BSerreFiniteModel

/-! The two actual arrows of the common geometric Serre roof. The right
arrow is identified with the original source projection by a proved strict
left square, and both arrows are genuine quasi-isomorphisms of Čech totals. -/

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
include hL
variable [((Scheme.Modules.pushforward C.embedding).obj L').IsFinitePresentation]
include hL'

/-- The original left arrow to the frozen actual common omega-dual Laurent total. -/
def arithmeticCommonTwistSerreRoofLeft :
    serreCechTotal (𝓞 K) C.dimension (arithmeticCommonTwistSerreTruncation C L L' hL hL' f) ⟶
      commonTwistDualTotalCech (𝓞 K) C.dimension
        ((Scheme.Modules.pushforward C.embedding).obj L)
        ((Scheme.Modules.pushforward C.embedding).obj L')
        ((Scheme.Modules.pushforward C.embedding).map f)
        (by have h := C.codimension_add_one; omega) :=
  serreCechTotalMap (𝓞 K) C.dimension (arithmeticCommonTwistSerreTruncationι C L L' hL hL' f) ≫
    (commonTwistDualTotalIso (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L)
      ((Scheme.Modules.pushforward C.embedding).obj L')
      ((Scheme.Modules.pushforward C.embedding).map f)
      (by have h := C.codimension_add_one; omega)).inv

/-- The original geometric right arrow to the translated Čech target. -/
def arithmeticCommonTwistSerreRoofRight :
    serreCechTotal (𝓞 K) C.dimension (arithmeticCommonTwistSerreTruncation C L L' hL hL' f) ⟶
      arithmeticSerreTranslatedCech C L hL :=
  serreCechTotalMap (𝓞 K) C.dimension (arithmeticCommonTwistSerreToSingle C L L' hL hL' f) ≫
    (serreCechSingleIso (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C L hL))
      (C.codimension : ℤ)).hom

/-- The common right roof restricts to exactly the original geometric roof
through the actual left resolution comparison. -/
theorem arithmeticCommonTwistSerreRoofRight_left :
    serreCechTotalMap (𝓞 K) C.dimension
        (arithmeticCommonTwistSerreTruncationLeft C L L' hL hL' f) ≫
      arithmeticCommonTwistSerreRoofRight C L L' hL hL' f = s3bSerreGeometricRoofRight C L hL := by
  change (serreCechTotalFunctor (𝓞 K) C.dimension).map _ ≫
    ((serreCechTotalFunctor (𝓞 K) C.dimension).map _ ≫ _) = _
  rw [← Category.assoc, ← Functor.map_comp, arithmeticCommonTwistSerreToSingle_left]
  rfl

theorem arithmeticCommonTwistSerreRoofLeft_quasiIso :
    QuasiIso (arithmeticCommonTwistSerreRoofLeft C L L' hL hL' f) := by
  letI := arithmeticCommonTwistSerreTruncationι_cech_quasiIso C L L' hL hL' f
  exact inferInstanceAs (QuasiIso (_ ≫ _))

/-- Its actual left square and original right-roof quasi-isomorphism prove
that the common geometric right arrow is a quasi-isomorphism. -/
theorem arithmeticCommonTwistSerreRoofRight_quasiIso :
    QuasiIso (arithmeticCommonTwistSerreRoofRight C L L' hL hL' f) := by
  let u := serreCechTotalMap (𝓞 K) C.dimension
    (arithmeticCommonTwistSerreTruncationLeft C L L' hL hL' f)
  let v := arithmeticCommonTwistSerreRoofRight C L L' hL hL' f
  letI := arithmeticCommonTwistSerreTruncationLeft_cech_quasiIso C L L' hL hL' f
  haveI : QuasiIso (u ≫ v) := by
    change QuasiIso (serreCechTotalMap _ _ _ ≫ arithmeticCommonTwistSerreRoofRight _ _ _ _ _ _)
    rw [arithmeticCommonTwistSerreRoofRight_left]
    exact s3bSerreGeometricRoofRight_quasiIso C L hL
  exact quasiIso_of_comp_left u v

/-- The actual left roof square preserves the frozen Laurent dual map and
its original column signs. -/
@[reassoc]
theorem arithmeticCommonTwistSerreRoofLeft_left :
    serreCechTotalMap (𝓞 K) C.dimension
        (arithmeticCommonTwistSerreTruncationLeft C L L' hL hL' f) ≫
      arithmeticCommonTwistSerreRoofLeft C L L' hL hL' f =
    s3bSerreGeometricRoofLeft C L ≫
      commonTwistDualCechLeft (𝓞 K) C.dimension
        ((Scheme.Modules.pushforward C.embedding).obj L)
        ((Scheme.Modules.pushforward C.embedding).obj L')
        ((Scheme.Modules.pushforward C.embedding).map f)
        (by have h := C.codimension_add_one; omega) := by
  apply (cancel_mono (commonTwistDualTotalIso (𝓞 K) C.dimension
    ((Scheme.Modules.pushforward C.embedding).obj L)
    ((Scheme.Modules.pushforward C.embedding).obj L')
    ((Scheme.Modules.pushforward C.embedding).map f)
    (by have h := C.codimension_add_one; omega)).hom).1
  simp only [arithmeticCommonTwistSerreRoofLeft, s3bSerreGeometricRoofLeft, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [commonTwistDualTotalLeft_naturality]
  simp only [Iso.inv_hom_id_assoc]
  simpa only [serreCechTotalMap, Functor.map_comp] using
    congrArg (fun u => (serreCechTotalFunctor (𝓞 K) C.dimension).map u)
      (CochainComplex.ιTruncLE_naturality
        (commonTwistDualSheafLeftZ (𝓞 K) C.dimension
          ((Scheme.Modules.pushforward C.embedding).obj L)
          ((Scheme.Modules.pushforward C.embedding).obj L')
          ((Scheme.Modules.pushforward C.embedding).map f)) (C.codimension : ℤ))

/-- The actual right roof square preserves the original transpose matrices
for the given source morphism. -/
@[reassoc]
theorem arithmeticCommonTwistSerreRoofLeft_right :
    serreCechTotalMap (𝓞 K) C.dimension
        (arithmeticCommonTwistSerreTruncationRight C L L' hL hL' f) ≫
      arithmeticCommonTwistSerreRoofLeft C L L' hL hL' f =
    s3bSerreGeometricRoofLeft C L' ≫
      commonTwistDualCechRight (𝓞 K) C.dimension
        ((Scheme.Modules.pushforward C.embedding).obj L)
        ((Scheme.Modules.pushforward C.embedding).obj L')
        ((Scheme.Modules.pushforward C.embedding).map f)
        (by have h := C.codimension_add_one; omega) := by
  apply (cancel_mono (commonTwistDualTotalIso (𝓞 K) C.dimension
    ((Scheme.Modules.pushforward C.embedding).obj L)
    ((Scheme.Modules.pushforward C.embedding).obj L')
    ((Scheme.Modules.pushforward C.embedding).map f)
    (by have h := C.codimension_add_one; omega)).hom).1
  simp only [arithmeticCommonTwistSerreRoofLeft, s3bSerreGeometricRoofLeft, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [commonTwistDualTotalRight_naturality]
  simp only [Iso.inv_hom_id_assoc]
  simpa only [serreCechTotalMap, Functor.map_comp] using
    congrArg (fun u => (serreCechTotalFunctor (𝓞 K) C.dimension).map u)
      (CochainComplex.ιTruncLE_naturality
        (commonTwistDualSheafRightZ (𝓞 K) C.dimension
          ((Scheme.Modules.pushforward C.embedding).obj L)
          ((Scheme.Modules.pushforward C.embedding).obj L')
          ((Scheme.Modules.pushforward C.embedding).map f)) (C.codimension : ℤ))

end Presented
end ArithCoh.SerreLambda
