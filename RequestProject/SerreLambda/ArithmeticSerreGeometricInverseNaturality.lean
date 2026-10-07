module

public import RequestProject.SerreLambda.ArithmeticSerreGeometricTraceNaturality
public import RequestProject.SerreLambda.TwoTermSerreInverseNaturality

/-! The actual trace-induced inverse is natural for the original source
morphism and the independently constructed target morphism. This conclusion
uses the proved geometric trace square, rather than assuming it. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.SerreLambda
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (L L' : C.X.Modules) (hL : LocallyRankOne L) (hL' : LocallyRankOne L') (f : L ⟶ L')
  (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C.toProjectiveFlatRelativeCurve L))
  (M' : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C.toProjectiveFlatRelativeCurve L'))
  (N : FiniteProjectiveModel (𝓞 K)
    (commonCechTruncation C.toProjectiveFlatRelativeCurve (arithmeticSerreTarget C L hL)))
  (N' : FiniteProjectiveModel (𝓞 K)
    (commonCechTruncation C.toProjectiveFlatRelativeCurve (arithmeticSerreTarget C L' hL')))

/-- A genuine homotopy square for the actual independent geometric inverses,
with no finite-presentation, trace-square, or resolution-comparison premise. -/
theorem arithmeticSerreGeometricModelInverse_naturality :
    Nonempty (TwoTermHomotopy
      ((arithmeticSerreTargetModelMap C L L' hL hL' f N N').comp
        (arithmeticSerreGeometricModelInverse C L' hL' M' N'))
      ((arithmeticSerreGeometricModelInverse C L hL M N).comp
        (dualHom (commonCechSourceModelMap C.toProjectiveFlatRelativeCurve f M M')))) :=
  twoTermSerreInverse_naturality
    (arithmeticSerreGeometricModelTrace C L hL M N)
    (arithmeticSerreGeometricModelTrace C L' hL' M' N')
    (arithmeticSerreGeometricModelInverse C L hL M N)
    (arithmeticSerreGeometricModelInverse C L' hL' M' N')
    (dualHom (commonCechSourceModelMap C.toProjectiveFlatRelativeCurve f M M'))
    (arithmeticSerreTargetModelMap C L L' hL hL' f N N')
    (arithmeticSerreGeometricModelTrace_isQuasiIso C L hL M N)
    (arithmeticSerreGeometricModelInverse_homotopy C L hL M N)
    (arithmeticSerreGeometricModelInverse_homotopy C L' hL' M' N')
    (arithmeticSerreGeometricModelTrace_naturality C L L' hL hL' f M M' N N').some

end ArithCoh.SerreLambda
