module

public import RequestProject.SerreLambda.ArithmeticS3BComparison
public import RequestProject.SerreLambda.ArithmeticSerreTarget
public import RequestProject.PNSerreDuality.FiniteModelShiftedDual
public import RequestProject.SerreLambda.S3BSerreCechQuasiIso
public import RequestProject.SerreLambda.S3BSerreCechSingle
public import RequestProject.SerreLambda.S3BSerreDualTotalComparison

/-! The actual finite-model Serre comparison, through the original geometric
roof and residue trace. Translation uses n ↦ c+n, keeping the original
two-term differential rather than adding a formal-shift sign. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped ZeroObject
open NumberField ArithCoh.Curves ArithCoh.PNSerre ArithCoh.RelativeCanonical
open ArithCoh.Projective ArithCoh.PNCoh DerivedCategory

namespace ArithCoh.SerreLambda

section TranslatedModel

variable {R : Type} [CommRing R]
  {C0 C1 : Type} [AddCommGroup C0] [AddCommGroup C1] [Module R C0] [Module R C1]
  {δ : C0 →ₗ[R] C1} (M : FiniteProjectiveModel R δ) (c : ℤ)

/-- The original finite model in degrees c,c+1, with its original differential. -/
def serreTranslatedFiniteModel : CochainComplex (ModuleCat R) ℤ :=
  (twoTermCochain M.d).extend (ComplexShape.embeddingUpIntGE c)

theorem serreTranslatedFiniteModel_projective (k : ℤ) :
    CategoryTheory.Projective ((serreTranslatedFiniteModel M c).X k) := by
  by_cases hk : c ≤ k
  · obtain ⟨q, hq⟩ : ∃ q : ℕ, c + q = k := ⟨(k - c).toNat, by omega⟩
    apply CategoryTheory.Projective.of_iso
      ((twoTermCochain M.d).extendXIso (ComplexShape.embeddingUpIntGE c) hq).symm
    rcases q with _ | _ | q
    · change CategoryTheory.Projective (ModuleCat.of R M.P0)
      infer_instance
    · change CategoryTheory.Projective (ModuleCat.of R M.P1)
      infer_instance
    · change CategoryTheory.Projective (0 : ModuleCat R)
      infer_instance
  · exact ((twoTermCochain M.d).isZero_extend_X (ComplexShape.embeddingUpIntGE c) k
      (fun q => by change c + (q : ℤ) ≠ k; omega)).projective

theorem serreTranslatedFiniteModel_isStrictlyLE :
    (serreTranslatedFiniteModel M c).IsStrictlyLE (c + 1) := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro k hk
  obtain ⟨q, hq⟩ : ∃ q : ℕ, c + q = k := ⟨(k - c).toNat, by omega⟩
  apply ((twoTermCochain M.d).extendXIso (ComplexShape.embeddingUpIntGE c) hq).isZero_iff.mpr
  rcases q with _ | _ | q
  · omega
  · omega
  · exact isZero_zero (ModuleCat R)

theorem serreTranslatedFiniteModel_isKProjective :
    (serreTranslatedFiniteModel M c).IsKProjective := by
  letI := serreTranslatedFiniteModel_isStrictlyLE M c
  letI (k : ℤ) := serreTranslatedFiniteModel_projective M c k
  exact CochainComplex.isKProjective_of_projective (serreTranslatedFiniteModel M c) (c + 1)

end TranslatedModel

section HomotopyLift

variable {R : Type} [CommRing R]
  {P T E : CochainComplex (ModuleCat.{0} R) ℤ} [P.IsKProjective]

/-- Lift the specified original model map through a specified quasi-isomorphism. -/
theorem serreKProjectiveLift_exists (b : T ⟶ E) (hb : QuasiIso b)
    (u : P ⟶ E) (hu : QuasiIso u) :
    ∃ v : P ⟶ T, Nonempty (Homotopy (v ≫ b) u) ∧ QuasiIso v := by
  letI := HasDerivedCategory.standard (ModuleCat.{0} R)
  letI := hb
  letI := hu
  let q := HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)
  let qb := q.map b
  have hnat : Qh.map qb = (quotientCompQhIso (ModuleCat R)).hom.app T ≫
      Q.map b ≫ (quotientCompQhIso (ModuleCat R)).inv.app E := by
    have h := (quotientCompQhIso (ModuleCat R)).hom.naturality b
    simp only [Functor.comp_map] at h
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  haveI : IsIso (Qh.map qb) := by rw [hnat]; infer_instance
  obtain ⟨v', hv'⟩ := (CochainComplex.IsKProjective.Qh_map_bijective P (q.obj T)).2
    (Qh.map (q.map u) ≫ inv (Qh.map qb))
  obtain ⟨v, rfl⟩ := q.map_surjective v'
  have hv : Qh.map (q.map v) = Qh.map (q.map u) ≫ inv (Qh.map qb) := hv'
  have htriangle : Homotopy (v ≫ b) u := by
    apply HomotopyCategory.homotopyOfEq
    apply (CochainComplex.IsKProjective.Qh_map_bijective P (q.obj E)).1
    simp only [Functor.map_comp]
    change Qh.map (q.map v) ≫ Qh.map qb = Qh.map (q.map u)
    rw [hv, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  haveI : QuasiIso (v ≫ b) := by
    rw [quasiIso_iff]
    intro k
    rw [quasiIsoAt_iff_isIso_homologyMap, htriangle.homologyMap_eq]
    infer_instance
  exact ⟨v, ⟨htriangle⟩, quasiIso_of_comp_right v b⟩

/-- Compatible lifts determine the same genuine chain-homotopy class. -/
theorem serreKProjectiveLift_homotopy (b : T ⟶ E) (hb : QuasiIso b)
    (u : P ⟶ E) (v w : P ⟶ T)
    (hv : Homotopy (v ≫ b) u) (hw : Homotopy (w ≫ b) u) :
    Nonempty (Homotopy v w) := by
  letI := HasDerivedCategory.standard (ModuleCat.{0} R)
  letI := hb
  let q := HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)
  let qb := q.map b
  have hnat : Qh.map qb = (quotientCompQhIso (ModuleCat R)).hom.app T ≫
      Q.map b ≫ (quotientCompQhIso (ModuleCat R)).inv.app E := by
    have h := (quotientCompQhIso (ModuleCat R)).hom.naturality b
    simp only [Functor.comp_map] at h
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  haveI : IsIso (Qh.map qb) := by rw [hnat]; infer_instance
  refine ⟨HomotopyCategory.homotopyOfEq v w ?_⟩
  apply (CochainComplex.IsKProjective.Qh_map_bijective P (q.obj T)).1
  apply (cancel_mono (Qh.map qb)).1
  change Qh.map (q.map v) ≫ Qh.map (q.map b) =
    Qh.map (q.map w) ≫ Qh.map (q.map b)
  simpa only [Functor.map_comp] using
    congrArg Qh.map (HomotopyCategory.eq_of_homotopy _ _ (hv.trans hw.symm))

end HomotopyLift

section ArithmeticTarget

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

def arithmeticSerreTargetFiniteModel :=
  commonCechFiniteModel C.toProjectiveFlatRelativeCurve
    (arithmeticSerreTarget C L hL) (arithmeticSerreTarget_locallyRankOne C L hL)

def arithmeticSerreTranslatedModel : CochainComplex (ModuleCat (𝓞 K)) ℤ :=
  serreTranslatedFiniteModel (arithmeticSerreTargetFiniteModel C L hL) (C.codimension : ℤ)

/-- Literal translated Cech realization of the independent geometric target. -/
def arithmeticSerreTranslatedCech : CochainComplex (ModuleCat (𝓞 K)) ℤ :=
  (sheafCechComplex (baseAction (pnBase (𝓞 K) C.dimension)
    ((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C L hL)))
    (pnSys (𝓞 K) C.dimension)).extend
      (ComplexShape.embeddingUpIntGE (C.codimension : ℤ))

def arithmeticSerreTranslatedModelToCech :
    arithmeticSerreTranslatedModel C L hL ⟶ arithmeticSerreTranslatedCech C L hL :=
  HomologicalComplex.extendMap
    (commonCechModelToFull C.toProjectiveFlatRelativeCurve
      (arithmeticSerreTarget C L hL) (arithmeticSerreTargetFiniteModel C L hL))
    (ComplexShape.embeddingUpIntGE (C.codimension : ℤ))

theorem arithmeticSerreTranslatedModelToCech_quasiIso :
    QuasiIso (arithmeticSerreTranslatedModelToCech C L hL) := by
  letI := commonCechModelToFull_quasiIso C.toProjectiveFlatRelativeCurve
    (arithmeticSerreTarget C L hL) (arithmeticSerreTarget_locallyRankOne C L hL)
    (arithmeticSerreTargetFiniteModel C L hL)
  exact (HomologicalComplex.quasiIso_extendMap_iff _ _
    (commonCechModelToFull C.toProjectiveFlatRelativeCurve
      (arithmeticSerreTarget C L hL) (arithmeticSerreTargetFiniteModel C L hL))
    (ComplexShape.embeddingUpIntGE (C.codimension : ℤ))).2 inferInstance

theorem arithmeticSerreTranslatedModel_isKProjective :
    (arithmeticSerreTranslatedModel C L hL).IsKProjective :=
  serreTranslatedFiniteModel_isKProjective (arithmeticSerreTargetFiniteModel C L hL)
    (C.codimension : ℤ)

end ArithmeticTarget

section GeometricRoof

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

section Presented

variable [((Scheme.Modules.pushforward C.embedding).obj L).IsFinitePresentation]

def s3bSerreGeometricRoofLeft :
    serreCechTotal (𝓞 K) C.dimension (s3bSerreTruncation C L) ⟶
      s3bDualTotalCech (𝓞 K) C.dimension ((Scheme.Modules.pushforward C.embedding).obj L)
        (by have h := C.codimension_add_one; omega) :=
  serreCechTotalMap (𝓞 K) C.dimension (s3bSerreTruncationι C L) ≫
    (s3bSerreDualTotalIso (𝓞 K) C.dimension ((Scheme.Modules.pushforward C.embedding).obj L)
      (by have h := C.codimension_add_one; omega)).inv

def s3bSerreGeometricRoofRight :
    serreCechTotal (𝓞 K) C.dimension (s3bSerreTruncation C L) ⟶
      arithmeticSerreTranslatedCech C L hL :=
  serreCechTotalMap (𝓞 K) C.dimension (s3bSerreTruncationToSingle C L hL) ≫
    (serreCechSingleIso (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C L hL))
      (C.codimension : ℤ)).hom

include hL in
theorem s3bSerreGeometricRoofLeft_quasiIso :
    QuasiIso (s3bSerreGeometricRoofLeft C L) := by
  letI := s3bSerreCechTruncationι_quasiIso C L hL
  exact inferInstanceAs (QuasiIso (_ ≫ _))

theorem s3bSerreGeometricRoofRight_quasiIso :
    QuasiIso (s3bSerreGeometricRoofRight C L hL) := by
  letI := s3bSerreCechTruncationToSingle_quasiIso C L hL
  exact inferInstanceAs (QuasiIso (_ ≫ _))

theorem s3bSerreFiniteLift_exists :
    ∃ v : arithmeticSerreTranslatedModel C L hL ⟶
        serreCechTotal (𝓞 K) C.dimension (s3bSerreTruncation C L),
      Nonempty (Homotopy (v ≫ s3bSerreGeometricRoofRight C L hL)
        (arithmeticSerreTranslatedModelToCech C L hL)) ∧ QuasiIso v := by
  letI := arithmeticSerreTranslatedModel_isKProjective C L hL
  exact serreKProjectiveLift_exists (s3bSerreGeometricRoofRight C L hL)
    (s3bSerreGeometricRoofRight_quasiIso C L hL)
    (arithmeticSerreTranslatedModelToCech C L hL)
    (arithmeticSerreTranslatedModelToCech_quasiIso C L hL)

def s3bSerreFiniteLift :
    arithmeticSerreTranslatedModel C L hL ⟶
      serreCechTotal (𝓞 K) C.dimension (s3bSerreTruncation C L) :=
  (s3bSerreFiniteLift_exists C L hL).choose

def s3bSerreFiniteLift_homotopy :
    Homotopy (s3bSerreFiniteLift C L hL ≫ s3bSerreGeometricRoofRight C L hL)
      (arithmeticSerreTranslatedModelToCech C L hL) :=
  (s3bSerreFiniteLift_exists C L hL).choose_spec.1.some

theorem s3bSerreFiniteLift_quasiIso : QuasiIso (s3bSerreFiniteLift C L hL) :=
  (s3bSerreFiniteLift_exists C L hL).choose_spec.2

/-- The original geometric roof and original residue trace give the actual
finite-model map, with the target's two terms in degrees c,c+1=N. -/
def s3bSerreFiniteComparison :
    arithmeticSerreTranslatedModel C L hL ⟶
      dualCx (arithmeticCommonModelComplex C.toProjectiveFlatRelativeCurve L hL) C.dimension :=
  s3bSerreFiniteLift C L hL ≫ s3bSerreGeometricRoofLeft C L ≫
    arithmeticS3BFiniteTrace C.toProjectiveFlatRelativeCurve L hL
      (by have h := C.codimension_add_one; omega)

theorem s3bSerreFiniteComparison_quasiIso :
    QuasiIso (s3bSerreFiniteComparison C L hL) := by
  letI := s3bSerreFiniteLift_quasiIso C L hL
  letI := s3bSerreGeometricRoofLeft_quasiIso C L hL
  letI := arithmeticS3BFiniteTrace_quasiIso C.toProjectiveFlatRelativeCurve L hL
    (by have h := C.codimension_add_one; omega)
  exact inferInstanceAs (QuasiIso (_ ≫ _ ≫ _))

theorem s3bSerreFiniteComparison_lift_independent
    (v : arithmeticSerreTranslatedModel C L hL ⟶
      serreCechTotal (𝓞 K) C.dimension (s3bSerreTruncation C L))
    (hv : Homotopy (v ≫ s3bSerreGeometricRoofRight C L hL)
      (arithmeticSerreTranslatedModelToCech C L hL)) :
    Nonempty (Homotopy
      (v ≫ s3bSerreGeometricRoofLeft C L ≫
        arithmeticS3BFiniteTrace C.toProjectiveFlatRelativeCurve L hL
          (by have h := C.codimension_add_one; omega))
      (s3bSerreFiniteComparison C L hL)) := by
  letI := arithmeticSerreTranslatedModel_isKProjective C L hL
  obtain ⟨h⟩ := serreKProjectiveLift_homotopy
    (s3bSerreGeometricRoofRight C L hL) (s3bSerreGeometricRoofRight_quasiIso C L hL)
    (arithmeticSerreTranslatedModelToCech C L hL)
    v (s3bSerreFiniteLift C L hL) hv (s3bSerreFiniteLift_homotopy C L hL)
  exact ⟨h.compRight (s3bSerreGeometricRoofLeft C L ≫
    arithmeticS3BFiniteTrace C.toProjectiveFlatRelativeCurve L hL
      (by have h := C.codimension_add_one; omega))⟩

end Presented

def arithmeticS3BSerreFiniteComparison :
    arithmeticSerreTranslatedModel C L hL ⟶
      dualCx (arithmeticCommonModelComplex C.toProjectiveFlatRelativeCurve L hL) C.dimension := by
  letI := s3bArithmeticSource_isFinitePresentation C L hL
  exact s3bSerreFiniteComparison C L hL

theorem arithmeticS3BSerreFiniteComparison_quasiIso :
    QuasiIso (arithmeticS3BSerreFiniteComparison C L hL) := by
  letI := s3bArithmeticSource_isFinitePresentation C L hL
  exact s3bSerreFiniteComparison_quasiIso C L hL

end GeometricRoof

end ArithCoh.SerreLambda
