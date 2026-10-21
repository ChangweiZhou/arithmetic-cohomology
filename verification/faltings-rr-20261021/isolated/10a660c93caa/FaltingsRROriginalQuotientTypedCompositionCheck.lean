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

private def arithmeticSupportFirstCompComponent (N : C.X.Modules) :
    (Scheme.Modules.pullback (arithmeticComplexSupportFirst C σ E)).obj
        ((Scheme.Modules.pullback E.ι).obj N) ⟶
      (Scheme.Modules.pullback (arithmeticComplexSupportFirst C σ E ≫ E.ι)).obj N :=
  (Scheme.Modules.pullbackComp (arithmeticComplexSupportFirst C σ E) E.ι).hom.app N


private def arithmeticSupportCongrComponent (N : C.X.Modules) :
    (Scheme.Modules.pullback (arithmeticComplexSupportFirst C σ E ≫ E.ι)).obj N ⟶
      (Scheme.Modules.pullback
        (arithmeticComplexSupportInclusion C σ E ≫ complexFibreι C σ)).obj N :=
  (Scheme.Modules.pullbackCongr
    (arithmeticComplexSupportInclusion_first C σ E).symm).hom.app N


private def arithmeticSupportLastCompComponent (N : C.X.Modules) :
    (Scheme.Modules.pullback
      (arithmeticComplexSupportInclusion C σ E ≫ complexFibreι C σ)).obj N ⟶
        (Scheme.Modules.pullback (arithmeticComplexSupportInclusion C σ E)).obj
          ((Scheme.Modules.pullback (complexFibreι C σ)).obj N) :=
  (Scheme.Modules.pullbackComp (arithmeticComplexSupportInclusion C σ E)
    (complexFibreι C σ)).inv.app N


-- Assemble only the three typed original constituents. This is not a new comparison.
private def arithmeticSupportCoefficientFactor (N : C.X.Modules) :
    (Scheme.Modules.pullback (arithmeticComplexSupportFirst C σ E)).obj
      ((Scheme.Modules.pullback E.ι).obj N) ⟶
    (Scheme.Modules.pullback (arithmeticComplexSupportInclusion C σ E)).obj
      ((Scheme.Modules.pullback (complexFibreι C σ)).obj N) :=
  arithmeticSupportFirstCompComponent C σ E N ≫
    arithmeticSupportCongrComponent C σ E N ≫
    arithmeticSupportLastCompComponent C σ E N

#check arithmeticSupportCoefficientFactor

#print axioms arithmeticSupportCoefficientFactor
end ArithCoh.Faltings.RiemannRochConstruction
