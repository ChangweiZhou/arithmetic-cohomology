module

public import RequestProject.SerreLambda.S3BSerreTwoTermComparison

/-! Actual two-component homotopies extracted from the checked Serre roof. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace ArithCoh.SerreLambda

section Homotopies
variable {R : Type} [CommRing R]
  {P0 P1 Q0 Q1 : Type} [AddCommGroup P0] [Module R P0]
  [AddCommGroup P1] [Module R P1] [AddCommGroup Q0] [Module R Q0]
  [AddCommGroup Q1] [Module R Q1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}

/-- The literal degree-one-to-zero component of a genuine cochain homotopy. -/
def twoTermHomotopyOfCochainHomotopy
    {f g : twoTermCochain dP ⟶ twoTermCochain dQ} (H : Homotopy f g) :
    TwoTermHomotopy (twoTermHomOfCochainMap f) (twoTermHomOfCochainMap g) where
  h := (H.hom 1 0).hom
  h0 := by
    have h := H.comm 0
    rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel 0 1 from rfl),
      prevD_eq_zero _ 0 (by simp), add_zero, twoTermCochain_d_zero] at h
    apply sub_eq_iff_eq_add.mpr
    simpa only [twoTermHomOfCochainMap, ModuleCat.hom_add,
      ModuleCat.hom_comp, ModuleCat.hom_ofHom] using congrArg (fun m => m.hom) h
  h1 := by
    have h := H.comm 1
    rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel 1 2 from rfl),
      prevD_eq _ (show (ComplexShape.up ℕ).Rel 0 1 from rfl),
      twoTermCochain_d_succ, zero_comp, zero_add, twoTermCochain_d_zero] at h
    apply sub_eq_iff_eq_add.mpr
    simpa only [twoTermHomOfCochainMap, ModuleCat.hom_add,
      ModuleCat.hom_comp, ModuleCat.hom_ofHom] using congrArg (fun m => m.hom) h

/-- Full faithfulness of the literal translation also reflects actual homotopies. -/
def twoTermMapOfExtension_homotopy (c : ℤ)
    {f g : (twoTermCochain dP).extend (ComplexShape.embeddingUpIntGE c) ⟶
      (twoTermCochain dQ).extend (ComplexShape.embeddingUpIntGE c)} (H : Homotopy f g) :
    Homotopy (twoTermMapOfExtension c f) (twoTermMapOfExtension c g) :=
  Homotopy.ofExtend (show Homotopy
    (HomologicalComplex.extendMap (twoTermMapOfExtension c f) (ComplexShape.embeddingUpIntGE c))
    (HomologicalComplex.extendMap (twoTermMapOfExtension c g) (ComplexShape.embeddingUpIntGE c)) by
      simpa only [twoTermMapOfExtension_map] using H)

end Homotopies

section Arithmetic
open AlgebraicGeometry NumberField ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.PNSerre
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
  [((Scheme.Modules.pushforward C.embedding).obj L).IsFinitePresentation]

/-- The same two-term Serre map obtained from a specified compatible roof lift. -/
def s3bSerreTwoTermOfLift
    (v : arithmeticSerreTranslatedModel C L hL ⟶
      serreCechTotal (𝓞 K) C.dimension (s3bSerreTruncation C L)) :
    TwoTermHom (arithmeticSerreTargetFiniteModel C L hL).d
      (DRR.dualD (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).d) :=
  twoTermHomOfCochainMap (twoTermMapOfExtension (C.codimension : ℤ)
    ((v ≫ s3bSerreGeometricRoofLeft C L ≫
      arithmeticS3BFiniteTrace C.toProjectiveFlatRelativeCurve L hL
        (by have h := C.codimension_add_one; omega)) ≫
      (finiteModelShiftedDualTwoTermIsoAt
        (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL)
        C.dimension C.codimension (by have h := C.codimension_add_one; omega)).hom))

/-- Compatible choices in the checked geometric roof give a literal
TwoTermHomotopy, suitable for the integral determinant homotopy law. -/
theorem s3bSerreTwoTermComparison_lift_independent
    (v : arithmeticSerreTranslatedModel C L hL ⟶
      serreCechTotal (𝓞 K) C.dimension (s3bSerreTruncation C L))
    (hv : Homotopy (v ≫ s3bSerreGeometricRoofRight C L hL)
      (arithmeticSerreTranslatedModelToCech C L hL)) :
    Nonempty (TwoTermHomotopy (s3bSerreTwoTermOfLift C L hL v)
      (arithmeticS3BSerreTwoTermComparison C L hL)) := by
  obtain ⟨H⟩ := s3bSerreFiniteComparison_lift_independent C L hL v hv
  let e := finiteModelShiftedDualTwoTermIsoAt
    (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL)
    (C.dimension : ℤ) (C.codimension : ℤ)
    (by have h := C.codimension_add_one; omega)
  have actualHomotopy := twoTermHomotopyOfCochainHomotopy
    (twoTermMapOfExtension_homotopy (C.codimension : ℤ) (H.compRight e.hom))
  exact ⟨actualHomotopy⟩

end Arithmetic
end ArithCoh.SerreLambda
