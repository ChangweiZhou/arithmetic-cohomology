module

public import RequestProject.Round4E.ProjectiveCurve
public import RequestProject.DRR.Divisor.TwistLocalFramesCore
public import RequestProject.DRR.Divisor.CartierLineH0FiniteCore
public import RequestProject.ClosedImmersion.SchemeClosedEmbeddingCohomologyCore

/-! Actual original supported H0 endpoints, reusing native finite-flat Cartier
H0 and the closed-immersion base-linear comparison. Candidate pending check. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
namespace ArithCoh.DRR.Divisor
variable {K : Type} [Field K] [NumberField K]

/-- Literal supported quotient H0 compared with native H0 on the same support. -/
def originalRestrictQuotH0LinearEquiv
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (N : C.X.Modules) :
    HR (baseHom C.f) (restrictQuot E.ι N) 0 ≃ₗ[𝓞 K]
      HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0 :=
  ArithCoh.ClosedImmersion.closedImmersion_sheafH_overBase_linearEquiv E.ι _ 0 C.f

/-- Finiteness for the original support, without ambient H0/H1 finiteness. -/
theorem originalRestrictQuotH0_finite
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Module.Finite (𝓞 K) (HR (baseHom C.f) (restrictQuot E.ι N) 0) := by
  haveI := cartierLineH0_finite E ((Scheme.Modules.pullback E.ι).obj N)
    (pullback_locallyRankOne E.ι N hN)
  exact Module.Finite.equiv (originalRestrictQuotH0LinearEquiv C E N).symm

/-- Projectivity on the original integral supported H0 carrier. -/
theorem originalRestrictQuotH0_projective
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Module.Projective (𝓞 K) (HR (baseHom C.f) (restrictQuot E.ι N) 0) := by
  haveI := cartierLineH0_projective E ((Scheme.Modules.pullback E.ι).obj N)
    (pullback_locallyRankOne E.ι N hN)
  exact Module.Projective.of_equiv (originalRestrictQuotH0LinearEquiv C E N).symm

theorem originalInnerSupportedH0_finite
    (C : ProjectiveFlatRelativeCurve K) (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Module.Finite (𝓞 K) (HR (baseHom C.f) (restrictQuot E.ι (twistDown F.ι N)) 0) :=
  originalRestrictQuotH0_finite C E (twistDown F.ι N)
    (locallyRankOne_twistDown F.ι N F.cartier hN)

theorem originalInnerSupportedH0_projective
    (C : ProjectiveFlatRelativeCurve K) (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Module.Projective (𝓞 K) (HR (baseHom C.f) (restrictQuot E.ι (twistDown F.ι N)) 0) :=
  originalRestrictQuotH0_projective C E (twistDown F.ι N)
    (locallyRankOne_twistDown F.ι N F.cartier hN)

theorem originalOuterSupportedH0_finite
    (C : ProjectiveFlatRelativeCurve K) (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Module.Finite (𝓞 K) (HR (baseHom C.f) (restrictQuot F.ι N) 0) :=
  originalRestrictQuotH0_finite C F N hN

theorem originalOuterSupportedH0_projective
    (C : ProjectiveFlatRelativeCurve K) (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Module.Projective (𝓞 K) (HR (baseHom C.f) (restrictQuot F.ι N) 0) :=
  originalRestrictQuotH0_projective C F N hN
end ArithCoh.DRR.Divisor
