module

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentNativeLocalRankOne
public import RequestProject.DRR.Divisor.PositiveTwistCommonFramesCore
public import RequestProject.Archimedean.OriginalClosedImmersionIdealComparison

/-!
# Native vertical Cartier positive twist, reusing the DRR cocycle machinery

The real original vertical component C_v is not finite flat over O_K,
so it cannot be passed into the DRR horizontal RelEffCartierDivisor
structure. Its SAME original immersion kernel has instead been
proved locally rank one as its native immersionIdealSheaf.

DRR's *generic* CommonFrames / inverse-cocycle construction does not
require finiteness or flatness over the arithmetic base. This module
specializes those generic results directly to the original component
ideal module, producing the actual positive line twist and its inverse
tensor identity. It does not reconstruct Čech cocycles, tensor
cancellation, or another horizontal-divisor insertion theorem.

The still-missing piece is the normalized canonical inclusion map
N -> N(C_v) and its original vertical cohomological/arithmetic
determinant exact sequence. A bare Picard-line isomorphism does not
establish the arithmetic chi increment.

Verification status is recorded in the accompanying focused receipt.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The shared original-module frames for a genuine arithmetic
line N and the SAME original height-one component ideal sheaf. -/
noncomputable def originalRegularModel_verticalCommonFrames
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ArithCoh.DRR.Divisor.CommonFrames N
      (ArithCoh.RelativeCanonical.immersionIdealSheaf (originalVerticalComponentImmersion C x v hx)) :=
  ArithCoh.DRR.Divisor.commonFrames N
    (ArithCoh.RelativeCanonical.immersionIdealSheaf (originalVerticalComponentImmersion C x v hx))
    hN (originalRegularModel_componentImmersionIdeal_locallyRankOne
      C hregular hdim x v hx)

/-- N(C_v) built by the existing inverse ideal-cocycle tensor recipe.
The vertical component ideal is the original scheme-theoretic
immersion kernel, not an independently chosen line. -/
noncomputable def originalRegularModel_verticalPositiveTwist
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) : C.X.Modules :=
  (originalRegularModel_verticalCommonFrames C hregular hdim x v hx N hN).invGF

/-- The original vertical positive twist remains an actual line
sheaf by the existing DRR CommonFrames construction. -/
theorem originalRegularModel_verticalPositiveTwist_locallyRankOne
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    LocallyRankOne
      (originalRegularModel_verticalPositiveTwist C hregular hdim x v hx N hN) :=
  (originalRegularModel_verticalCommonFrames C hregular hdim x v hx N hN).invGF_locallyRankOne

/-- SAME-ideal negative-times-positive twist cancellation, given by
the donor's original cocycle tensor isomorphism. This is not yet the
canonical inclusion or the original arithmetic determinant formula. -/
noncomputable def originalRegularModel_verticalPositiveTwist_cancel
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    sheafTensor (ArithCoh.RelativeCanonical.immersionIdealSheaf (originalVerticalComponentImmersion C x v hx))
      (originalRegularModel_verticalPositiveTwist C hregular hdim x v hx N hN) ≅ N :=
  (originalRegularModel_verticalCommonFrames C hregular hdim x v hx N hN).tensorInvGFIso

/-- The same cancellation read on the native ideal module `(ker i).toModules`
(the ideal-data subscheme's ideal), through the canonical comparison
`immersionIdealSheaf i ≅ (ker i).toModules`. Consumers written against the
native subscheme use this form; the original cancellation above is unchanged. -/
noncomputable def originalRegularModel_verticalPositiveTwist_cancelNative
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    sheafTensor (originalVerticalComponentImmersion C x v hx).ker.toModules
      (originalRegularModel_verticalPositiveTwist C hregular hdim x v hx N hN) ≅ N :=
  letI := originalVerticalComponent_isClosedImmersion C x v hx
  sheafTensorIso
      (ArithCoh.Archimedean.originalClosedImmersion_idealModulesIso
        (originalVerticalComponentImmersion C x v hx)).symm
      (Iso.refl _) ≪≫
    originalRegularModel_verticalPositiveTwist_cancel C hregular hdim x v hx N hN

end ArithCoh.Faltings.Calculus
