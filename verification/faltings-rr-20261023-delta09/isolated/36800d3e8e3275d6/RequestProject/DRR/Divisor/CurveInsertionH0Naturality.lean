import RequestProject.DRR.Divisor.InsertionCohomologyMaps
import RequestProject.DRR.Divisor.CurveInsertionSequence
import RequestProject.SerreLambda.CommonCechH0Naturality

/-!
# The actual divisor insertion maps on Čech cycles and geometric H⁰ agree

Both squares use the original common Čech truncation, original inclusion and
restriction sheaf maps and the already constructed closed-immersion transport.
No acyclicity or determinant equality is assumed.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000

namespace ArithCoh.DRR.Divisor
open InsertionMaps SerreLambda

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

#eval IO.eprintln "HORIZONTAL_ROW before curveInsertionH0_injection"

/-- The genuine common Čech kernel inclusion induces the geometric H⁰ inclusion. -/
theorem curveInsertionH0_injection
    (x : TwoTermH0 (commonCechTruncation C (twistDown E.ι N))) :
    commonCechTruncationH0 C N
      ((ExtensionModel.ambientInjection (curveInsertionExact C E N hN)).H0map x) =
    acyclicInsertionInjection E N (commonCechTruncationH0 C (twistDown E.ι N) x) := by
  rw [curveInsertionExact_injection]
  exact commonCechTruncationH0_naturality C (insertionSequence E.ι N).f x

#eval IO.eprintln "HORIZONTAL_ROW before curveInsertionH0_projection"

/-- The genuine common Čech quotient map induces actual restriction to the divisor. -/
theorem curveInsertionH0_projection (x : TwoTermH0 (commonCechTruncation C N)) :
    curveInsertionQuotientH0 C E N
      ((ExtensionModel.ambientProjection (curveInsertionExact C E N hN)).H0map x) =
    acyclicInsertionRestriction E N (commonCechTruncationH0 C N x) := by
  rw [curveInsertionExact_projection]
  change restrictQuot_linearEquiv E.ι C.f N 0
    (commonCechTruncationH0 C (restrictQuot E.ι N)
      ((commonCechTruncationMap C (insertionSequence E.ι N).g).H0map x)) = _
  have h := commonCechTruncationH0_naturality C (insertionSequence E.ι N).g x
  exact congrArg (restrictQuot_linearEquiv E.ι C.f N 0) h

end ArithCoh.DRR.Divisor


#eval IO.eprintln "HORIZONTAL_ROW module complete RequestProject.DRR.Divisor.CurveInsertionH0Naturality"
#print axioms ArithCoh.DRR.Divisor.curveInsertionH0_injection
#print axioms ArithCoh.DRR.Divisor.curveInsertionH0_projection
