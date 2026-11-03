module

public import RequestProject.DRR.OriginalOmegaCarriersCore
public import RequestProject.DRR.Divisor.CartierLineH0FiniteCore

/-! Literal native H0 of the original omega and omega-square Cartier restrictions.
This specializes the checked native Cartier-line donor without a finite-H0,
projectivity, basis or replacement-carrier premise. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.DRR.HorizontalIteration
open ArithCoh.DRR.MumfordCanonicalDivisor
attribute [local instance] RestrictScalars.moduleOrig

namespace ArithCoh.Mumford.OriginalS6Divisor
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)

local instance originalOmegaNativeCartierAlgebra : Algebra (𝓞 K) Γ(E.D, ⊤) := (baseHom (E.ι ≫ C.f)).toAlgebra

/-- Actual omega-restriction sections, with the literal divisor-algebra action. -/
theorem originalOmega_nativeSections_invertible :
    Module.Invertible Γ(E.D, ⊤)
      (RestrictScalars (𝓞 K) Γ(E.D, ⊤)
        Γ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf, ⊤)) :=
  cartierLineSections_invertible E _
    (pullback_locallyRankOne E.ι _ (omegaLine C).rankOne)

/-- Actual omega-square restriction sections over the same divisor algebra. -/
theorem originalOmegaSquared_nativeSections_invertible :
    Module.Invertible Γ(E.D, ⊤)
      (RestrictScalars (𝓞 K) Γ(E.D, ⊤)
        Γ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C), ⊤)) :=
  cartierLineSections_invertible E _
    (pullback_locallyRankOne E.ι _ (omegaSquared_locallyRankOne C))

/-- Finiteness of the literal native H0 used by the original omega quotient. -/
theorem originalOmega_nativeH0_finite :
    Module.Finite (𝓞 K) (HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0) :=
  cartierLineH0_finite E _
    (pullback_locallyRankOne E.ι _ (omegaLine C).rankOne)

/-- Finiteness of the literal native H0 used by the original omega-square quotient. -/
theorem originalOmegaSquared_nativeH0_finite :
    Module.Finite (𝓞 K) (HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0) :=
  cartierLineH0_finite E _
    (pullback_locallyRankOne E.ι _ (omegaSquared_locallyRankOne C))

/-- Projectivity over the original ring of integers, without a finiteness premise. -/
theorem originalOmega_nativeH0_projective :
    Module.Projective (𝓞 K) (HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0) :=
  cartierLineH0_projective E _
    (pullback_locallyRankOne E.ι _ (omegaLine C).rankOne)

/-- Projectivity of the original omega-square native Cartier H0. -/
theorem originalOmegaSquared_nativeH0_projective :
    Module.Projective (𝓞 K) (HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0) :=
  cartierLineH0_projective E _
    (pullback_locallyRankOne E.ι _ (omegaSquared_locallyRankOne C))

end ArithCoh.Mumford.OriginalS6Divisor
