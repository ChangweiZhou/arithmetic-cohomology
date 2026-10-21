import FaltingsRROriginalQuotientH0Construction07Check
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

-- Only the exact scalar-witness family from the accepted QH0 owner.
private def arithmeticComplexQuotientSectionsType (N : C.X.Modules)
    (p : arithmeticComplexSupport C σ E ⟶ Spec (CommRingCat.of ℂ)) : Type :=
  let q := arithmeticComplexSupportInclusion C σ E
  let M := complexLine C σ N
  letI := p.sectionsAlgebra (⊤ : (arithmeticComplexSupport C σ E).Opens)
  letI : Module ℂ Γ((Scheme.Modules.pullback q).obj M, ⊤) :=
    Module.compHom _ (algebraMap ℂ Γ(arithmeticComplexSupport C σ E, ⊤))
  HR (baseHom (complexFibreMap C σ)) (restrictQuot q M) 0 ≃ₗ[ℂ]
    Γ((Scheme.Modules.pullback q).obj M, ⊤)

local macro "arithmeticComplexQuotientH0Sections" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0Construction07Check
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexQuotientH0Sections)

set_option stderrAsMessages false
run_cmd do
  let err ← IO.getStderr
  err.putStrLn "RR original H0 owner: before exact T argument"
  err.flush

-- Only the original equivalence's exact typed argument boundary.
-- No transport identity or original H0AddEquiv normalization is asserted.
private def arithmeticComplexQuotientOwnerEquiv (N : C.X.Modules) :
    arithmeticComplexQuotientSectionsType C σ E N
      (arithmeticComplexSupportMap C σ E) := by
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "RR original H0 owner: exact T statement elaborated"
    err.flush
  exact arithmeticComplexQuotientH0Sections C σ E N

#print axioms arithmeticComplexQuotientOwnerEquiv
end ArithCoh.Faltings.RiemannRochConstruction
