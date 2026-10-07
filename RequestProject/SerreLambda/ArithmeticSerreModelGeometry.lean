module

public import RequestProject.SerreLambda.FiniteModelShiftedDualNaturality
public import RequestProject.SerreLambda.S3BSerreTwoTermInverse
public import RequestProject.SerreLambda.ArithmeticSerreGeometricRoof

/-! Independently form the original geometric Serre roof on arbitrary finite
projective models of its two actual Čech truncations. The source S3B lift and
target geometric-roof lift are newly constructed from those models' actual
augmentations; they are not obtained by conjugating the chosen Serre map. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.PNSerre

namespace ArithCoh.SerreLambda
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

variable
  (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C.toProjectiveFlatRelativeCurve L))
  (N : FiniteProjectiveModel (𝓞 K)
    (commonCechTruncation C.toProjectiveFlatRelativeCurve (arithmeticSerreTarget C L hL)))

/-- The source model has its own lift through the original S3B augmentation,
including proved quasi-isomorphism of its actual shifted dual. -/
theorem arithmeticS3BModelLift_exists :
    ∃ a : finiteProjectiveModelComplex M ⟶
      s3bTotalCech (𝓞 K) C.dimension
        (arithmeticSerrePushforward C.toProjectiveFlatRelativeCurve L hL)
        (by have h := C.codimension_add_one; omega),
      Nonempty (Homotopy
        (a ≫ s3bAugmentation (𝓞 K) C.dimension
          (arithmeticSerrePushforward C.toProjectiveFlatRelativeCurve L hL)
          (by have h := C.codimension_add_one; omega))
        (commonCechModelToFullZ C.toProjectiveFlatRelativeCurve L M)) ∧
      QuasiIso a ∧ QuasiIso (dualCxMap (N := (C.dimension : ℤ)) a) :=
  exists_finiteProjectiveModel_s3b_comparison (𝓞 K) C.dimension
    (arithmeticSerrePushforward C.toProjectiveFlatRelativeCurve L hL)
    (by have h := C.codimension_add_one; omega) M
    (commonCechModelToFullZ C.toProjectiveFlatRelativeCurve L M)
    (commonCechModelToFullZ_quasiIso C.toProjectiveFlatRelativeCurve L hL M)

def arithmeticS3BModelLift : finiteProjectiveModelComplex M ⟶
    s3bTotalCech (𝓞 K) C.dimension
      (arithmeticSerrePushforward C.toProjectiveFlatRelativeCurve L hL)
      (by have h := C.codimension_add_one; omega) :=
  (arithmeticS3BModelLift_exists C L hL M).choose

def arithmeticS3BModelLift_homotopy :
    Homotopy
      (arithmeticS3BModelLift C L hL M ≫ s3bAugmentation (𝓞 K) C.dimension
        (arithmeticSerrePushforward C.toProjectiveFlatRelativeCurve L hL)
        (by have h := C.codimension_add_one; omega))
      (commonCechModelToFullZ C.toProjectiveFlatRelativeCurve L M) :=
  (arithmeticS3BModelLift_exists C L hL M).choose_spec.1.some

theorem arithmeticS3BModelLift_quasiIso : QuasiIso (arithmeticS3BModelLift C L hL M) :=
  (arithmeticS3BModelLift_exists C L hL M).choose_spec.2.1

theorem arithmeticS3BModelLift_dual_quasiIso :
    QuasiIso (dualCxMap (N := (C.dimension : ℤ)) (arithmeticS3BModelLift C L hL M)) :=
  (arithmeticS3BModelLift_exists C L hL M).choose_spec.2.2

/-- The arbitrary target model's original translated Čech augmentation. -/
def arithmeticSerreModelToTranslatedCech :
    serreTranslatedFiniteModel N (C.codimension : ℤ) ⟶ arithmeticSerreTranslatedCech C L hL :=
  HomologicalComplex.extendMap
    (commonCechModelToFull C.toProjectiveFlatRelativeCurve (arithmeticSerreTarget C L hL) N)
    (ComplexShape.embeddingUpIntGE (C.codimension : ℤ))

theorem arithmeticSerreModelToTranslatedCech_quasiIso :
    QuasiIso (arithmeticSerreModelToTranslatedCech C L hL N) := by
  have h := commonCechModelToFull_quasiIso C.toProjectiveFlatRelativeCurve
    (arithmeticSerreTarget C L hL) (arithmeticSerreTarget_locallyRankOne C L hL) N
  exact (HomologicalComplex.quasiIso_extendMap_iff _ _ _
    (ComplexShape.embeddingUpIntGE (C.codimension : ℤ))).2 h

/-- Construct the target model's own geometric-roof lift from its original
Čech map, rather than transporting a previously chosen lift. -/
theorem arithmeticSerreGeometricModelLift_exists :
    ∃ v : serreTranslatedFiniteModel N (C.codimension : ℤ) ⟶
      serreCechTotal (𝓞 K) C.dimension (arithmeticSerreTruncation C L hL),
      Nonempty (Homotopy (v ≫ arithmeticSerreGeometricRoofRight C L hL)
        (arithmeticSerreModelToTranslatedCech C L hL N)) ∧ QuasiIso v := by
  letI := serreTranslatedFiniteModel_isKProjective N (C.codimension : ℤ)
  exact serreKProjectiveLift_exists (arithmeticSerreGeometricRoofRight C L hL)
    (arithmeticSerreGeometricRoofRight_quasiIso C L hL)
    (arithmeticSerreModelToTranslatedCech C L hL N)
    (arithmeticSerreModelToTranslatedCech_quasiIso C L hL N)

def arithmeticSerreGeometricModelLift :
    serreTranslatedFiniteModel N (C.codimension : ℤ) ⟶
      serreCechTotal (𝓞 K) C.dimension (arithmeticSerreTruncation C L hL) :=
  (arithmeticSerreGeometricModelLift_exists C L hL N).choose

def arithmeticSerreGeometricModelLift_homotopy :
    Homotopy (arithmeticSerreGeometricModelLift C L hL N ≫ arithmeticSerreGeometricRoofRight C L hL)
      (arithmeticSerreModelToTranslatedCech C L hL N) :=
  (arithmeticSerreGeometricModelLift_exists C L hL N).choose_spec.1.some

theorem arithmeticSerreGeometricModelLift_quasiIso :
    QuasiIso (arithmeticSerreGeometricModelLift C L hL N) :=
  (arithmeticSerreGeometricModelLift_exists C L hL N).choose_spec.2

/-- The original residue trace and geometric Ext roof, assembled independently
on the two arbitrary models. -/
def arithmeticSerreGeometricModelTranslatedTrace :
    serreTranslatedFiniteModel N (C.codimension : ℤ) ⟶
      (twoTermCochain (DRR.dualD M.d)).extend (ComplexShape.embeddingUpIntGE (C.codimension : ℤ)) :=
  arithmeticSerreGeometricModelLift C L hL N ≫ arithmeticSerreGeometricRoofLeft C L hL ≫
    s3bTotalTraceMap (𝓞 K) C.dimension
      (arithmeticSerrePushforward C.toProjectiveFlatRelativeCurve L hL)
      (by have h := C.codimension_add_one; omega) ≫
    dualCxMap (arithmeticS3BModelLift C L hL M) ≫
    (finiteModelShiftedDualTwoTermIsoAt M C.dimension C.codimension
      (by have h := C.codimension_add_one; omega)).hom

theorem arithmeticSerreGeometricModelTranslatedTrace_quasiIso :
    QuasiIso (arithmeticSerreGeometricModelTranslatedTrace C L hL M N) := by
  letI := arithmeticSerreGeometricModelLift_quasiIso C L hL N
  letI := arithmeticSerreGeometricRoofLeft_quasiIso C L hL
  letI := s3bTotalTraceMap_quasiIso (𝓞 K) C.dimension
    (arithmeticSerrePushforward C.toProjectiveFlatRelativeCurve L hL)
    (by have h := C.codimension_add_one; omega)
  letI := arithmeticS3BModelLift_dual_quasiIso C L hL M
  exact inferInstanceAs (QuasiIso (_ ≫ _ ≫ _ ≫ _ ≫ _))

def arithmeticSerreGeometricModelTrace : TwoTermHom N.d (DRR.dualD M.d) :=
  twoTermHomOfCochainMap (twoTermMapOfExtension (C.codimension : ℤ)
    (arithmeticSerreGeometricModelTranslatedTrace C L hL M N))

theorem arithmeticSerreGeometricModelTrace_isQuasiIso :
    IsQuasiIso (arithmeticSerreGeometricModelTrace C L hL M N) :=
  twoTermHomOfCochainMap_isQuasiIso _
    (twoTermMapOfExtension_quasiIso (C.codimension : ℤ) _
      (arithmeticSerreGeometricModelTranslatedTrace_quasiIso C L hL M N))

theorem arithmeticSerreGeometricModelInverse_exists :
    ∃ u : TwoTermHom (DRR.dualD M.d) N.d,
      Nonempty (TwoTermHomotopy ((arithmeticSerreGeometricModelTrace C L hL M N).comp u)
        (TwoTermHom.id _)) :=
  exists_lift_of_quasiIso (TwoTermHom.id _) (arithmeticSerreGeometricModelTrace C L hL M N)
    (arithmeticSerreGeometricModelTrace_isQuasiIso C L hL M N)

def arithmeticSerreGeometricModelInverse : TwoTermHom (DRR.dualD M.d) N.d :=
  (arithmeticSerreGeometricModelInverse_exists C L hL M N).choose

def arithmeticSerreGeometricModelInverse_homotopy :
    TwoTermHomotopy
      ((arithmeticSerreGeometricModelTrace C L hL M N).comp
        (arithmeticSerreGeometricModelInverse C L hL M N)) (TwoTermHom.id _) :=
  (arithmeticSerreGeometricModelInverse_exists C L hL M N).choose_spec.some

theorem arithmeticSerreGeometricModelInverse_isQuasiIso :
    IsQuasiIso (arithmeticSerreGeometricModelInverse C L hL M N) :=
  isQuasiIso_of_comp_homotopy (isQuasiIso_id _)
    (arithmeticSerreGeometricModelTrace_isQuasiIso C L hL M N) _
    (arithmeticSerreGeometricModelInverse_homotopy C L hL M N)

end ArithCoh.SerreLambda
