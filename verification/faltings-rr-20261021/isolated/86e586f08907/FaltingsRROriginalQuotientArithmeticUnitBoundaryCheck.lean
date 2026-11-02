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

#eval do
  IO.println "RR unit boundary: before first arithmetic composition-unit declaration"
  (← IO.getStdout).flush

private theorem arithmeticSupport_comp_unit_component
    (N : C.X.Modules) (s : Γ(N, ⊤)) :
    let a := arithmeticComplexSupportFirst C σ E
    ((Scheme.Modules.pullbackComp a E.ι).inv.app N).app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction (a ≫ E.ι)).unit.app N).app ⊤ s) =
    ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app
      ((Scheme.Modules.pullback E.ι).obj N)).app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N).app ⊤ s) := by
  run_tac do
    IO.println "RR unit boundary: normalized statement elaborated"
    (← IO.getStdout).flush
  have h := originalPullbackComp_unit (arithmeticComplexSupportFirst C σ E) E.ι N
  run_tac do
    IO.println "RR unit boundary: original composition-unit instantiated"
    (← IO.getStdout).flush
  have ht := congrArg (fun z => z.app ⊤ s) h
  run_tac do
    IO.println "RR unit boundary: original top-section equality instantiated"
    (← IO.getStdout).flush
  exact ht

#print axioms arithmeticSupport_comp_unit_component
end ArithCoh.Faltings.RiemannRochConstruction
