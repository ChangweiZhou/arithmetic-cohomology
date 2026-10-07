module

public import RequestProject.SerreLambda.CommonTwistSerreLiftNaturality
public import RequestProject.SerreLambda.CommonTwistFiniteTraceNaturality
public import RequestProject.SerreLambda.GeometricTraceNaturalityAssembly

/-! Naturality of the actual geometric Serre trace for the original
line-sheaf map. The common strict resolution, original signed Ext-coordinate
target square, original residue-trace squares, and K-projective uniqueness
are assembled before extracting the literal two-term maps. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory HomologicalComplex NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.PNSerre
namespace ArithCoh.SerreLambda
attribute [local irreducible] arithmeticSerreTarget
  arithmeticSerreGeometricModelTranslatedTrace arithmeticSerreGeometricModelLift
  arithmeticS3BModelLift arithmeticSerreGeometricRoofLeft arithmeticCommonTwistFiniteTrace
  arithmeticSerreTargetModelMap commonCechSourceModelMap
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (L L' : C.X.Modules) (hL : LocallyRankOne L) (hL' : LocallyRankOne L') (f : L ⟶ L')
  (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C.toProjectiveFlatRelativeCurve L))
  (M' : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C.toProjectiveFlatRelativeCurve L'))
  (N : FiniteProjectiveModel (𝓞 K)
    (commonCechTruncation C.toProjectiveFlatRelativeCurve (arithmeticSerreTarget C L hL)))
  (N' : FiniteProjectiveModel (𝓞 K)
    (commonCechTruncation C.toProjectiveFlatRelativeCurve (arithmeticSerreTarget C L' hL')))

section Presented
variable [((Scheme.Modules.pushforward C.embedding).obj L).IsFinitePresentation]
  [((Scheme.Modules.pushforward C.embedding).obj L').IsFinitePresentation]
include hL hL'

set_option maxHeartbeats 800000 in
/-- Assembly of the proved actual roof and trace squares, in the original
translated complexes. Finite presentation is only an internal elaboration parameter. -/
theorem arithmeticSerreGeometricModelTranslatedTrace_naturality_presented :
    Nonempty (Homotopy
      (HomologicalComplex.extendMap (twoTermCochainMap
          (arithmeticSerreTargetModelMap C L L' hL hL' f N N'))
        (ComplexShape.embeddingUpIntGE (C.codimension : ℤ)) ≫
        arithmeticSerreGeometricModelTranslatedTrace C L hL M N)
      (arithmeticSerreGeometricModelTranslatedTrace C L' hL' M' N' ≫
        HomologicalComplex.extendMap (twoTermCochainMap (dualHom
          (commonCechSourceModelMap C.toProjectiveFlatRelativeCurve f M M')))
          (ComplexShape.embeddingUpIntGE (C.codimension : ℤ)))) := by
  trace "geometric-trace: assembly proof entered"
  let g := HomologicalComplex.extendMap (twoTermCochainMap
    (arithmeticSerreTargetModelMap C L L' hL hL' f N N'))
    (ComplexShape.embeddingUpIntGE (C.codimension : ℤ))
  let eM := finiteModelShiftedDualTwoTermIsoAt M C.dimension C.codimension
    (by have h := C.codimension_add_one; omega)
  let eM' := finiteModelShiftedDualTwoTermIsoAt M' C.dimension C.codimension
    (by have h := C.codimension_add_one; omega)
  let a := finiteModelCochainMapAlong M M'
    (commonCechSourceModelMap C.toProjectiveFlatRelativeCurve f M M')
  have hcoord : dualCxMap (N := (C.dimension : ℤ)) a ≫ eM.hom =
      eM'.hom ≫ HomologicalComplex.extendMap (twoTermCochainMap (dualHom
        (commonCechSourceModelMap C.toProjectiveFlatRelativeCurve f M M')))
        (ComplexShape.embeddingUpIntGE (C.codimension : ℤ)) :=
    finiteModelShiftedDualTwoTermIsoAt_naturalityAlong M M'
      (commonCechSourceModelMap C.toProjectiveFlatRelativeCurve f M M')
      C.dimension C.codimension (by have h := C.codimension_add_one; omega)
  trace "geometric-trace: dual coordinates formed"
  let Hl := (arithmeticCommonTwistFiniteTrace_left C L L' hL hL' f M).some
  trace "geometric-trace: left trace homotopy selected"
  let Hr := (arithmeticCommonTwistFiniteTrace_right C L L' hL hL' f M M').some
  trace "geometric-trace: right trace homotopy selected"
  let Ht := (arithmeticCommonTwistSerreLift_naturality C L L' hL hL' f N N').some
  trace "geometric-trace: three actual homotopies obtained"
  have H := geometricTraceNaturalityAssembly g
    (arithmeticSerreGeometricModelLift C L hL N)
    (arithmeticSerreGeometricModelLift C L' hL' N')
    (serreCechTotalMap (𝓞 K) C.dimension
      (arithmeticCommonTwistSerreTruncationLeft C L L' hL hL' f))
    (serreCechTotalMap (𝓞 K) C.dimension
      (arithmeticCommonTwistSerreTruncationRight C L L' hL hL' f))
    (arithmeticCommonTwistSerreRoofLeft C L L' hL hL' f)
    (arithmeticSerreGeometricRoofLeft C L hL)
    (arithmeticSerreGeometricRoofLeft C L' hL')
    (commonTwistDualCechLeft (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L)
      ((Scheme.Modules.pushforward C.embedding).obj L')
      ((Scheme.Modules.pushforward C.embedding).map f)
      (by have h := C.codimension_add_one; omega))
    (commonTwistDualCechRight (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L)
      ((Scheme.Modules.pushforward C.embedding).obj L')
      ((Scheme.Modules.pushforward C.embedding).map f)
      (by have h := C.codimension_add_one; omega))
    (arithmeticCommonTwistFiniteTrace C L L' hL hL' f M)
    (s3bTotalTraceMap (𝓞 K) C.dimension
      (arithmeticSerrePushforward C.toProjectiveFlatRelativeCurve L hL)
      (by have h := C.codimension_add_one; omega) ≫
        dualCxMap (arithmeticS3BModelLift C L hL M))
    (s3bTotalTraceMap (𝓞 K) C.dimension
      (arithmeticSerrePushforward C.toProjectiveFlatRelativeCurve L' hL')
      (by have h := C.codimension_add_one; omega) ≫
        dualCxMap (arithmeticS3BModelLift C L' hL' M'))
    (dualCxMap a) eM.hom eM'.hom
    (HomologicalComplex.extendMap (twoTermCochainMap (dualHom
      (commonCechSourceModelMap C.toProjectiveFlatRelativeCurve f M M')))
      (ComplexShape.embeddingUpIntGE (C.codimension : ℤ)))
    (by simpa only [arithmeticSerreGeometricRoofLeft] using
      arithmeticCommonTwistSerreRoofLeft_left C L L' hL hL' f)
    (by simpa only [arithmeticSerreGeometricRoofLeft] using
      arithmeticCommonTwistSerreRoofLeft_right C L L' hL hL' f)
    Hl (by simpa only [Category.assoc] using Hr) Ht hcoord
  trace "geometric-trace: abstract assembly specialized"
  refine ⟨?_⟩
  simpa only [Category.assoc, arithmeticSerreGeometricModelTranslatedTrace] using H

end Presented

/-- Actual geometric trace naturality with finite presentation derived from
the original line frames. No common roof, trace square, or extra arithmetic
hypothesis is supplied by the caller. -/
theorem arithmeticSerreGeometricModelTranslatedTrace_naturality :
    Nonempty (Homotopy
      (HomologicalComplex.extendMap (twoTermCochainMap
          (arithmeticSerreTargetModelMap C L L' hL hL' f N N'))
        (ComplexShape.embeddingUpIntGE (C.codimension : ℤ)) ≫
        arithmeticSerreGeometricModelTranslatedTrace C L hL M N)
      (arithmeticSerreGeometricModelTranslatedTrace C L' hL' M' N' ≫
        HomologicalComplex.extendMap (twoTermCochainMap (dualHom
          (commonCechSourceModelMap C.toProjectiveFlatRelativeCurve f M M')))
          (ComplexShape.embeddingUpIntGE (C.codimension : ℤ)))) := by
  letI := s3bArithmeticSource_isFinitePresentation C L hL
  letI := s3bArithmeticSource_isFinitePresentation C L' hL'
  exact arithmeticSerreGeometricModelTranslatedTrace_naturality_presented
    C L L' hL hL' f M M' N N'

/-- The actual two-term trace square retains the original negative transpose,
kernel and full cokernel for every original line-sheaf morphism. -/
theorem arithmeticSerreGeometricModelTrace_naturality :
    Nonempty (TwoTermHomotopy
      ((arithmeticSerreGeometricModelTrace C L hL M N).comp
        (arithmeticSerreTargetModelMap C L L' hL hL' f N N'))
      ((dualHom (commonCechSourceModelMap C.toProjectiveFlatRelativeCurve f M M')).comp
        (arithmeticSerreGeometricModelTrace C L' hL' M' N'))) := by
  let H := (arithmeticSerreGeometricModelTranslatedTrace_naturality C L L' hL hL' f M M' N N').some
  unfold arithmeticSerreGeometricModelTrace
  exact ⟨twoTermTranslatedNaturalityHomotopy
    (R := 𝓞 K) (P0 := N'.P0) (P1 := N'.P1) (Q0 := N.P0) (Q1 := N.P1)
    (S0 := Module.Dual (𝓞 K) M'.P1) (S1 := Module.Dual (𝓞 K) M'.P0)
    (T0 := Module.Dual (𝓞 K) M.P1) (T1 := Module.Dual (𝓞 K) M.P0)
    (dP := N'.d) (dQ := N.d) (dS := DRR.dualD M'.d) (dT := DRR.dualD M.d)
    (C.codimension : ℤ)
    (arithmeticSerreTargetModelMap C L L' hL hL' f N N')
    (dualHom (commonCechSourceModelMap C.toProjectiveFlatRelativeCurve f M M'))
    (arithmeticSerreGeometricModelTranslatedTrace C L hL M N)
    (arithmeticSerreGeometricModelTranslatedTrace C L' hL' M' N') H⟩

end ArithCoh.SerreLambda
