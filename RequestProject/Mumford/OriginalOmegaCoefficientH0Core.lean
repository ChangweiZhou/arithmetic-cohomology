module

public import RequestProject.Mumford.OriginalOmegaDivisorChartsCore
public import RequestProject.Mumford.OriginalOmegaNativeH0Core
public import RequestProject.Mumford.OriginalS6CartierAlgebraProjectiveCore

/-! Literal original omega coefficient modules and their actual native-H0 maps. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Geom
open ArithCoh.DRR.Divisor ArithCoh.DRR.HorizontalIteration
open ArithCoh.DRR.MumfordCanonicalDivisor
open scoped TensorProduct
attribute [local instance] RestrictScalars.moduleOrig

namespace ArithCoh.Mumford.OriginalS6Divisor
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
attribute [local instance] originalCartierAlgebraInstance
variable (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

abbrev originalOmegaCoefficientModule :=
    RestrictScalars (𝓞 K) Γ(E.D, ⊤)
      Γ(chartModule (originalDivisorOpens C E a)
        (originalOmegaCocycle C E a), ⊤)

abbrev originalOmegaSquaredCoefficientModule :=
    RestrictScalars (𝓞 K) Γ(E.D, ⊤)
      Γ(chartModule (originalDivisorOpens C E a)
        (originalOmegaSquaredCocycle C E a), ⊤)

def originalOmegaH0ToCoefficient :
    HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0 ≃ₗ[𝓞 K]
        originalOmegaCoefficientModule C E a :=
  quotientH0ToChartSections C E (omegaLine C).sheaf
    (originalOmegaCocycle C E a) (originalOmegaRestrictedChartIso C E a)

def originalOmegaSquaredH0ToCoefficient :
    HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0 ≃ₗ[𝓞 K]
        originalOmegaSquaredCoefficientModule C E a :=
  quotientH0ToChartSections C E (omegaSquaredSheaf C)
    (originalOmegaSquaredCocycle C E a) (originalOmegaSquaredRestrictedChartIso C E a)

theorem originalOmegaH0ToCoefficient_eq_intrinsic :
    originalOmegaH0ToCoefficient C E a =
      (quotientH0ToSections C E (omegaLine C).sheaf).trans
        ((originalRestrictedIntrinsicChartEquiv (R := 𝓞 K)
          (originalOmegaRestrictedChartIso C E a)).restrictScalars (𝓞 K)) :=
  quotientH0ToChartSections_eq_intrinsic C E _ _ _

theorem originalOmegaSquaredH0ToCoefficient_eq_intrinsic :
    originalOmegaSquaredH0ToCoefficient C E a =
      (quotientH0ToSections C E (omegaSquaredSheaf C)).trans
        ((originalRestrictedIntrinsicChartEquiv (R := 𝓞 K)
          (originalOmegaSquaredRestrictedChartIso C E a)).restrictScalars (𝓞 K)) :=
  quotientH0ToChartSections_eq_intrinsic C E _ _ _

theorem originalOmegaCoefficient_finite :
    Module.Finite (𝓞 K) (originalOmegaCoefficientModule C E a) := by
  haveI := originalOmega_nativeH0_finite C E
  exact Module.Finite.equiv (originalOmegaH0ToCoefficient C E a)

theorem originalOmegaSquaredCoefficient_finite :
    Module.Finite (𝓞 K) (originalOmegaSquaredCoefficientModule C E a) := by
  haveI := originalOmegaSquared_nativeH0_finite C E
  exact Module.Finite.equiv (originalOmegaSquaredH0ToCoefficient C E a)

theorem originalOmegaCoefficient_projective :
    Module.Projective (𝓞 K) (originalOmegaCoefficientModule C E a) := by
  haveI := originalOmega_nativeH0_projective C E
  exact Module.Projective.of_equiv (originalOmegaH0ToCoefficient C E a)

theorem originalOmegaSquaredCoefficient_projective :
    Module.Projective (𝓞 K) (originalOmegaSquaredCoefficientModule C E a) := by
  haveI := originalOmegaSquared_nativeH0_projective C E
  exact Module.Projective.of_equiv (originalOmegaSquaredH0ToCoefficient C E a)

end ArithCoh.Mumford.OriginalS6Divisor
