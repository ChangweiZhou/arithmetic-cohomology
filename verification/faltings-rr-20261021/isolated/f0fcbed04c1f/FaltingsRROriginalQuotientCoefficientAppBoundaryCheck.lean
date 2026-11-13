import FaltingsRROriginalQuotientDefinitions
import FaltingsRiemannRochBaseChange
import RequestProject.DRR.Divisor.RelativeCartierCore
import RequestProject.DRR.Divisor.SupportedQuotientH1
import RequestProject.ClosedImmersion.PushforwardSectionsCore
import RequestProject.Archimedean.OriginalPullbackUnitNaturality

/-! Exact finite-support component of arithmetic RR.  This file constructs
H0 base change for the original supported restriction quotient using its
actual affine support, and retains the original restriction-unit sections.
It does not assert an unproved global base-change isomorphism of quotient sheaves. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2000
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open scoped TensorProduct

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (E : RelEffCartierDivisor C.f)

run_cmd do
  let err ← IO.getStderr
  err.putStrLn "RR coefficient app boundary: before exact Iso.app hom"
  err.flush

private theorem arithmeticSupport_coefficient_Iso_app (N : C.X.Modules) :
    (arithmeticComplexSupportCoefficientIso C σ E N).hom =
      (arithmeticComplexSupportPullbackIso C σ E).hom.app N := by
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "RR coefficient app boundary: statement elaborated"
    err.flush
  exact Iso.app_hom (arithmeticComplexSupportPullbackIso C σ E) N

#print axioms arithmeticSupport_coefficient_Iso_app
end ArithCoh.Faltings.RiemannRochConstruction
