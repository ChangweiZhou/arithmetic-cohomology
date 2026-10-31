module

public import RequestProject.SerreLambda.ArithmeticSerreModelLiftComparison
public import RequestProject.SerreLambda.GeometricTraceHomotopyAssembly
public import RequestProject.SerreLambda.ArithmeticSerreChosenTraceFactorization

/-! The independently recomputed geometric trace on arbitrary finite models
is homotopic to the original trace conjugated by the genuine S4 comparisons.
This is the geometric identification gate: it uses the actual roof, residue
trace, augmentations and literal shifted-dual coordinates. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory HomologicalComplex NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.PNSerre
namespace ArithCoh.SerreLambda
attribute [local irreducible] commonCechFiniteModel arithmeticSerreTarget
  arithmeticS3BSerreTranslatedTwoTermMap arithmeticSerreGeometricModelTranslatedTrace
  arithmeticSerreGeometricModelLift arithmeticS3BModelLift arithmeticS3BComparison
  arithmeticSerreFiniteLift s3bTotalTraceMap
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
variable
  (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C.toProjectiveFlatRelativeCurve L))
  (N : FiniteProjectiveModel (𝓞 K)
    (commonCechTruncation C.toProjectiveFlatRelativeCurve (arithmeticSerreTarget C L hL)))

-- Specializing the already proved generic composition at the original arithmetic
-- models requires more definitional-conversion fuel; the bound is local to this theorem.
set_option maxHeartbeats 800000 in
/-- The full chain-homotopy square, before extracting two terms. -/
theorem arithmeticSerreGeometricModelTranslatedTrace_comparison :
    Nonempty (Homotopy (arithmeticSerreGeometricModelTranslatedTrace C L hL M N)
      (HomologicalComplex.extendMap (twoTermCochainMap
          (projectiveModel_comparison N (arithmeticSerreTargetFiniteModel C L hL)))
        (ComplexShape.embeddingUpIntGE (C.codimension : ℤ)) ≫
       arithmeticS3BSerreTranslatedTwoTermMap C L hL ≫
       HomologicalComplex.extendMap (twoTermCochainMap (dualHom
          (projectiveModel_comparison M (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL))))
        (ComplexShape.embeddingUpIntGE (C.codimension : ℤ)))) := by
  let P := commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL
  let Q := arithmeticSerreTargetFiniteModel C L hL
  let a := finiteModelCochainMap M P (projectiveModel_comparison M P)
  let b := HomologicalComplex.extendMap (twoTermCochainMap (projectiveModel_comparison N Q))
    (ComplexShape.embeddingUpIntGE (C.codimension : ℤ))
  let da := HomologicalComplex.extendMap (twoTermCochainMap
    (dualHom (projectiveModel_comparison M P))) (ComplexShape.embeddingUpIntGE (C.codimension : ℤ))
  let olda := arithmeticS3BComparison C.toProjectiveFlatRelativeCurve L hL
    (by have h := C.codimension_add_one; omega)
  let eM := finiteModelShiftedDualTwoTermIsoAt M C.dimension C.codimension
    (by have h := C.codimension_add_one; omega)
  let eP := finiteModelShiftedDualTwoTermIsoAt P C.dimension C.codimension
    (by have h := C.codimension_add_one; omega)
  let t := s3bTotalTraceMap (𝓞 K) C.dimension
    (arithmeticSerrePushforward C.toProjectiveFlatRelativeCurve L hL)
    (by have h := C.codimension_add_one; omega)
  obtain ⟨Ha⟩ := arithmeticS3BModelLift_comparison C L hL M
  obtain ⟨Hv⟩ := arithmeticSerreGeometricModelLift_comparison C L hL N
  have hcoord : dualCxMap (N := (C.dimension : ℤ)) a ≫ eM.hom = eP.hom ≫ da :=
    finiteModelShiftedDualTwoTermIsoAt_naturality M P (projectiveModel_comparison M P)
      C.dimension C.codimension (by have h := C.codimension_add_one; omega)
  have H := geometricTraceHomotopyAssembly (C.dimension : ℤ)
    (arithmeticS3BModelLift C L hL M) olda a
    (arithmeticSerreGeometricModelLift C L hL N) (arithmeticSerreFiniteLift C L hL) b
    (arithmeticSerreGeometricRoofLeft C L hL ≫ t) eM.hom eP.hom da Ha Hv hcoord
  refine ⟨?_⟩
  simpa only [arithmeticSerreGeometricModelTranslatedTrace,
    arithmeticS3BSerreTranslatedTwoTermMap_factorization, Category.assoc] using H

-- After the drr-branch merge (shared infra split into Core modules) this definitional
-- conversion needs more fuel than the default; the bound is local to this theorem.
set_option maxHeartbeats 400000 in
/-- The exact two-term geometric map, including its original differential and
full cokernel, agrees up to homotopy with the transported chosen trace. -/
theorem arithmeticSerreGeometricModelTrace_comparison :
    Nonempty (TwoTermHomotopy (arithmeticSerreGeometricModelTrace C L hL M N)
      ((dualHom (projectiveModel_comparison M
        (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL))).comp
        ((arithmeticS3BSerreTwoTermComparison C L hL).comp
          (projectiveModel_comparison N (arithmeticSerreTargetFiniteModel C L hL))))) := by
  obtain ⟨H⟩ := arithmeticSerreGeometricModelTranslatedTrace_comparison C L hL M N
  have H' := twoTermHomotopyOfCochainHomotopy
    (twoTermMapOfExtension_homotopy (C.codimension : ℤ) H)
  refine ⟨?_⟩
  simpa only [arithmeticSerreGeometricModelTrace, arithmeticS3BSerreTwoTermComparison,
    twoTermMapOfExtension_comp, twoTermHomOfCochainMap_comp, twoTermMapOfExtension_extend,
    twoTermHom_comp_assoc] using H'

end ArithCoh.SerreLambda
