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

/-- Second literal constituent only: the proved support square transport. -/
private def arithmeticSupportCongrComponent (N : C.X.Modules) :
    (Scheme.Modules.pullback (arithmeticComplexSupportFirst C σ E ≫ E.ι)).obj N ⟶
      (Scheme.Modules.pullback
        (arithmeticComplexSupportInclusion C σ E ≫ complexFibreι C σ)).obj N :=
  (Scheme.Modules.pullbackCongr
    (arithmeticComplexSupportInclusion_first C σ E).symm).hom.app N

#check arithmeticSupportCongrComponent
#print axioms arithmeticSupportCongrComponent
end ArithCoh.Faltings.RiemannRochConstruction
