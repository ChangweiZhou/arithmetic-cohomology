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

-- Exact existing component-composition law, first on opaque original module functors.
private theorem originalModulesNatTrans_three_app {X Y : Scheme}
    {F₀ F₁ F₂ F₃ : X.Modules ⥤ Y.Modules}
    (α : F₀ ⟶ F₁) (β : F₁ ⟶ F₂) (γ : F₂ ⟶ F₃) (N : X.Modules) :
    (α ≫ β ≫ γ).app N = α.app N ≫ β.app N ≫ γ.app N := by
  rw [CategoryTheory.NatTrans.comp_app, CategoryTheory.NatTrans.comp_app]

#print axioms originalModulesNatTrans_three_app
set_option stderrAsMessages false
run_cmd do
  let err ← IO.getStderr
  err.putStrLn "RR opaque component: before exact original map specialization"
  err.flush

-- No original coefficient equality or expected specialized type is supplied here.
private def arithmeticSupportTripleAppWitness (N : C.X.Modules) :=
  originalModulesNatTrans_three_app
    (Scheme.Modules.pullbackComp (arithmeticComplexSupportFirst C σ E) E.ι).hom
    (Scheme.Modules.pullbackCongr
      (arithmeticComplexSupportInclusion_first C σ E).symm).hom
    (Scheme.Modules.pullbackComp (arithmeticComplexSupportInclusion C σ E)
      (complexFibreι C σ)).inv N


private theorem arithmeticSupport_pullbackIso_hom_factor :
    (arithmeticComplexSupportPullbackIso C σ E).hom =
      (Scheme.Modules.pullbackComp (arithmeticComplexSupportFirst C σ E) E.ι).hom ≫
        (Scheme.Modules.pullbackCongr
          (arithmeticComplexSupportInclusion_first C σ E).symm).hom ≫
        (Scheme.Modules.pullbackComp (arithmeticComplexSupportInclusion C σ E)
          (complexFibreι C σ)).inv := by
  rfl

run_cmd do
  let err ← IO.getStderr
  err.putStrLn "RR opaque component02: before transitivity of exact original witnesses"
  err.flush

-- Both proof types are inferred; no conversion to a named coefficient factor is attempted.
private def arithmeticSupportFactorWitness (N : C.X.Modules) :=
  (CategoryTheory.NatTrans.congr_app
    (arithmeticSupport_pullbackIso_hom_factor C σ E) N).trans
      (arithmeticSupportTripleAppWitness C σ E N)

#check arithmeticSupportFactorWitness
#print axioms arithmeticSupportFactorWitness
end ArithCoh.Faltings.RiemannRochConstruction
