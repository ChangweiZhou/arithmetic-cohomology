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
  err.putStrLn "RR coefficient sections: before declaration"
  err.flush

private def arithmeticSupportCoefficientSections (N : C.X.Modules) :
    let L := (Scheme.Modules.pullback E.ι).obj N
    let Lσ := (Scheme.Modules.pullback (arithmeticComplexSupportFirst C σ E)).obj L
    let Tσ := (Scheme.Modules.pullback (arithmeticComplexSupportInclusion C σ E)).obj
      (complexLine C σ N)
    letI := (arithmeticComplexSupportMap C σ E).sectionsAlgebra
      (⊤ : (arithmeticComplexSupport C σ E).Opens)
    letI : Module ℂ Γ(Lσ, ⊤) :=
      Module.compHom _ (algebraMap ℂ Γ(arithmeticComplexSupport C σ E, ⊤))
    letI : Module ℂ Γ(Tσ, ⊤) :=
      Module.compHom _ (algebraMap ℂ Γ(arithmeticComplexSupport C σ E, ⊤))
    Γ(Lσ, ⊤) ≃ₗ[ℂ] Γ(Tσ, ⊤) := by
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "RR coefficient sections: statement elaborated"
    err.flush
  dsimp only
  let L := (Scheme.Modules.pullback E.ι).obj N
  let Lσ := (Scheme.Modules.pullback (arithmeticComplexSupportFirst C σ E)).obj L
  let Tσ := (Scheme.Modules.pullback (arithmeticComplexSupportInclusion C σ E)).obj
    (complexLine C σ N)
  letI := (arithmeticComplexSupportMap C σ E).sectionsAlgebra
    (⊤ : (arithmeticComplexSupport C σ E).Opens)
  letI : Module ℂ Γ(Lσ, ⊤) :=
    Module.compHom _ (algebraMap ℂ Γ(arithmeticComplexSupport C σ E, ⊤))
  letI : Module ℂ Γ(Tσ, ⊤) :=
    Module.compHom _ (algebraMap ℂ Γ(arithmeticComplexSupport C σ E, ⊤))
  let e₀ : Lσ ≅ Tσ := arithmeticComplexSupportCoefficientIso C σ E N
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "RR coefficient sections: exact sheaf Iso argument accepted"
    err.flush
  let e₁ : ModuleCat.of Γ(arithmeticComplexSupport C σ E, ⊤) Γ(Lσ, ⊤) ≅
      ModuleCat.of Γ(arithmeticComplexSupport C σ E, ⊤) Γ(Tσ, ⊤) :=
    (SheafOfModules.evaluation (arithmeticComplexSupport C σ E).ringCatSheaf
      (op (⊤ : (arithmeticComplexSupport C σ E).Opens))).mapIso e₀
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "RR coefficient sections: exact evaluation Iso accepted"
    err.flush
  exact ((ModuleCat.restrictScalars
    (algebraMap ℂ Γ(arithmeticComplexSupport C σ E, ⊤))).mapIso e₁).toLinearEquiv

#print axioms arithmeticSupportCoefficientSections
end ArithCoh.Faltings.RiemannRochConstruction
