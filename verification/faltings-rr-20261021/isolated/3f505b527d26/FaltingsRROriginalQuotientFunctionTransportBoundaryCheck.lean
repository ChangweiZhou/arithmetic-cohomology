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

#check arithmeticComplexQuotientSectionsType

-- No original sections map or equality transport is unfolded here.
private def arithmeticComplexQuotientSectionsFunction (N : C.X.Modules)
    (p : arithmeticComplexSupport C σ E ⟶ Spec (CommRingCat.of ℂ))
    (e : arithmeticComplexQuotientSectionsType C σ E N p) :
    HR (baseHom (complexFibreMap C σ))
      (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)) 0 →
    Γ((Scheme.Modules.pullback (arithmeticComplexSupportInclusion C σ E)).obj
      (complexLine C σ N), ⊤) := by
  let q := arithmeticComplexSupportInclusion C σ E
  let M := complexLine C σ N
  letI := p.sectionsAlgebra (⊤ : (arithmeticComplexSupport C σ E).Opens)
  letI : Module ℂ Γ((Scheme.Modules.pullback q).obj M, ⊤) :=
    Module.compHom _ (algebraMap ℂ Γ(arithmeticComplexSupport C σ E, ⊤))
  let e' : HR (baseHom (complexFibreMap C σ)) (restrictQuot q M) 0 ≃ₗ[ℂ]
      Γ((Scheme.Modules.pullback q).obj M, ⊤) := e
  exact e'.toAddEquiv.toFun

private theorem arithmeticComplexQuotientSectionsFunction_transport
    (N : C.X.Modules)
    (p p' : arithmeticComplexSupport C σ E ⟶ Spec (CommRingCat.of ℂ))
    (h : p = p') (e : arithmeticComplexQuotientSectionsType C σ E N p) :
    arithmeticComplexQuotientSectionsFunction C σ E N p' (h ▸ e) =
      arithmeticComplexQuotientSectionsFunction C σ E N p e := by
  cases h
  rfl

#print axioms arithmeticComplexQuotientSectionsFunction_transport

end ArithCoh.Faltings.RiemannRochConstruction
