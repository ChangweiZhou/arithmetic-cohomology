module

public import RequestProject.SerreLambda.CommonTwistFiniteModelComparison
public import RequestProject.SerreLambda.CommonTwistTraceComparison

/-! The original polynomial residue trace, transported through the actual
common finite-model lift, has the two required homotopy squares. The right
square ends in dualCxMap of the finite-model lift of the original line-sheaf
map, rather than in an abstract map of cohomology groups. -/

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
variable
  (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C.toProjectiveFlatRelativeCurve L))
  (M' : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C.toProjectiveFlatRelativeCurve L'))

/-- The same original local residue trace on the common polynomial data,
followed by dualization of the actual finite-projective comparison. -/
def arithmeticCommonTwistFiniteTrace :
    commonTwistDualTotalCech (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L)
      ((Scheme.Modules.pushforward C.embedding).obj L')
      ((Scheme.Modules.pushforward C.embedding).map f)
      (by have h := C.codimension_add_one; omega) ⟶
    dualCx (finiteProjectiveModelComplex M) C.dimension :=
  commonTwistTotalTraceMap (𝓞 K) C.dimension
    ((Scheme.Modules.pushforward C.embedding).obj L)
    ((Scheme.Modules.pushforward C.embedding).obj L')
    ((Scheme.Modules.pushforward C.embedding).map f)
    (by have h := C.codimension_add_one; omega) ≫
      dualCxMap (arithmeticCommonTwistModelLift C L L' hL hL' f M)

theorem arithmeticCommonTwistFiniteTrace_quasiIso :
    QuasiIso (arithmeticCommonTwistFiniteTrace C L L' hL hL' f M) := by
  letI := commonTwistTotalTraceMap_quasiIso (𝓞 K) C.dimension
    ((Scheme.Modules.pushforward C.embedding).obj L)
    ((Scheme.Modules.pushforward C.embedding).obj L')
    ((Scheme.Modules.pushforward C.embedding).map f)
    (by have h := C.codimension_add_one; omega)
  letI := arithmeticCommonTwistModelLift_dual_quasiIso C L L' hL hL' f M
  exact inferInstanceAs (QuasiIso (_ ≫ _))

/-- The left trace square retains the independently chosen source S3B lift. -/
theorem arithmeticCommonTwistFiniteTrace_left :
    Nonempty (Homotopy
      (commonTwistDualCechLeft (𝓞 K) C.dimension
        ((Scheme.Modules.pushforward C.embedding).obj L)
        ((Scheme.Modules.pushforward C.embedding).obj L')
        ((Scheme.Modules.pushforward C.embedding).map f)
        (by have h := C.codimension_add_one; omega) ≫
          arithmeticCommonTwistFiniteTrace C L L' hL hL' f M)
      (s3bTotalTraceMap (𝓞 K) C.dimension
        (arithmeticSerrePushforward C.toProjectiveFlatRelativeCurve L hL)
        (by have h := C.codimension_add_one; omega) ≫
          dualCxMap (arithmeticS3BModelLift C L hL M))) := by
  obtain ⟨H⟩ := arithmeticCommonTwistModelLift_left C L L' hL hL' f M
  have H' := (dualCxHomotopy (N := (C.dimension : ℤ)) H).compLeft
    (s3bTotalTraceMap (𝓞 K) C.dimension
      (arithmeticSerrePushforward C.toProjectiveFlatRelativeCurve L hL)
      (by have h := C.codimension_add_one; omega))
  refine ⟨?_⟩
  simpa only [arithmeticCommonTwistFiniteTrace, ← Category.assoc,
    commonTwist_left_trace_square, dualCxMap_comp] using H'

/-- Exact right trace naturality for the original source-map finite-model
lift. No isomorphism assumption on the line-sheaf map is needed here. -/
theorem arithmeticCommonTwistFiniteTrace_right :
    Nonempty (Homotopy
      (commonTwistDualCechRight (𝓞 K) C.dimension
        ((Scheme.Modules.pushforward C.embedding).obj L)
        ((Scheme.Modules.pushforward C.embedding).obj L')
        ((Scheme.Modules.pushforward C.embedding).map f)
        (by have h := C.codimension_add_one; omega) ≫
          arithmeticCommonTwistFiniteTrace C L L' hL hL' f M)
      (s3bTotalTraceMap (𝓞 K) C.dimension
        (arithmeticSerrePushforward C.toProjectiveFlatRelativeCurve L' hL')
        (by have h := C.codimension_add_one; omega) ≫
          dualCxMap (arithmeticS3BModelLift C L' hL' M') ≫
          dualCxMap (finiteModelCochainMapAlong M M'
            (commonCechSourceModelMap C.toProjectiveFlatRelativeCurve f M M')))) := by
  obtain ⟨H⟩ := arithmeticCommonTwistModelLift_right C L L' hL hL' f M M'
  have H' := (dualCxHomotopy (N := (C.dimension : ℤ)) H).compLeft
    (s3bTotalTraceMap (𝓞 K) C.dimension
      (arithmeticSerrePushforward C.toProjectiveFlatRelativeCurve L' hL')
      (by have h := C.codimension_add_one; omega))
  refine ⟨?_⟩
  simpa only [arithmeticCommonTwistFiniteTrace, ← Category.assoc,
    commonTwist_right_trace_square, dualCxMap_comp] using H'

end Presented
end ArithCoh.SerreLambda
