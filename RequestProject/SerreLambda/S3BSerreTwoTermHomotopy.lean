module

public import RequestProject.SerreLambda.TwoTermCochainHomotopyCore

public import RequestProject.SerreLambda.S3BSerreTwoTermComparison

/-! Actual two-component homotopies extracted from the checked Serre roof. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace ArithCoh.SerreLambda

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

