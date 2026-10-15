module

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentSupportedSheafIso
public import RequestProject.PNSerreDuality.CohomologyCongr

/-!
# Original vertical component: real H⁰ and H¹, with finite O_K cohomology

The original component C_v and its native ideal-defined subscheme
are canonically isomorphic over X (the ACTUAL original arithmetic
surface). The preceding source constructs an iso
  j_*j^*N(C_v) ≅ i_*i^*N(C_v)
of real module sheaves on X.

The existing all-degree HR_linearEquiv_of_iso transports this
equivalence to their original base-linear sheaf cohomology.
Then the already proved (source-level) native supported finiteness
gives finite O_K-cohomology of the LITERAL original component
in EVERY degree. The pre-existing all-degree closed-immersion
transport identifies this with H^q(C_v,i^*N(C_v)).

In particular, both H⁰ and H¹ are actual finite O_K modules.
The H¹ term is retained. No finite-flat-horizontal H¹
vanishing or independent finite-field projective cohomology
finiteness premise is assumed.

All the new declarations are still SOURCE ONLY: the six
original insertion modules and subsequent joins have not
been Lean/Lake/kernel compiled or CI certified.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- Exactly the actual O_K-linear cohomology comparison between
the original component i and the native ideal-defined j;
no separate local system or scalar action is introduced. -/
noncomputable def originalRegularModel_verticalOriginalSupportedH_linearEquiv
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) (q : ℕ) :
    let i := originalVerticalComponentImmersion C x v hx
    let j := i.ker.subschemeι
    let M := originalRegularModel_verticalPositiveTwist
      C hregular hdim x v hx N hN
    HR (baseHom C.f) (ArithCoh.DRR.Divisor.restrictQuot j M) q ≃ₗ[𝓞 K]
    HR (baseHom C.f) (ArithCoh.DRR.Divisor.restrictQuot i M) q :=
  ArithCoh.PNCoh.HR_linearEquiv_of_iso (baseHom C.f)
    (originalRegularModel_verticalOriginalSupportedSheafIso
      C hregular hdim x v hx N hN) q

/-- Finite O_K-module structure of H^q on the LITERAL
original component's actual supported quotient in X.
In particular q=0,1 do not assume H¹=0. -/
theorem originalRegularModel_verticalOriginalSupportedHq_finite
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) (q : ℕ) :
    let i := originalVerticalComponentImmersion C x v hx
    let M := originalRegularModel_verticalPositiveTwist
      C hregular hdim x v hx N hN
    Module.Finite (𝓞 K)
      (HR (baseHom C.f)
        (ArithCoh.DRR.Divisor.restrictQuot i M) q) := by
  haveI : Module.Finite (𝓞 K)
      (HR (baseHom C.f)
        (ArithCoh.DRR.Divisor.restrictQuot
          ((originalVerticalComponentImmersion C x v hx).ker.subschemeι)
          (originalRegularModel_verticalPositiveTwist
            C hregular hdim x v hx N hN)) q) :=
    originalRegularModel_verticalNativeSupportedHq_finite
      C hregular hdim x v hx N hN q
  exact Module.Finite.equiv
    (originalRegularModel_verticalOriginalSupportedH_linearEquiv
      C hregular hdim x v hx N hN q)

/-- The supported cohomology of the ORIGINAL component on X is
the genuine original component H^q, O_K-linearly, in EVERY degree.
This is the exact embedding-to-source identification, not
an identification to the generic fibre or P¹. -/
noncomputable def originalRegularModel_verticalOriginalComponentH_linearEquiv
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) (q : ℕ) :
    let i := originalVerticalComponentImmersion C x v hx
    let M := originalRegularModel_verticalPositiveTwist
      C hregular hdim x v hx N hN
    HR (baseHom C.f)
      (ArithCoh.DRR.Divisor.restrictQuot i M) q ≃ₗ[𝓞 K]
      HR (baseHom (i ≫ C.f))
        ((Scheme.Modules.pullback i).obj M) q :=
  originalVerticalComponent_supportedH_linearEquiv C x v hx
    ((Scheme.Modules.pullback (originalVerticalComponentImmersion C x v hx)).obj
      (originalRegularModel_verticalPositiveTwist
        C hregular hdim x v hx N hN)) q

/-- The actual original proper finite-field component's H^q
is FINITE as an O_K-module, including both H⁰ and H¹. -/
theorem originalRegularModel_verticalOriginalComponentHq_finite
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) (q : ℕ) :
    let i := originalVerticalComponentImmersion C x v hx
    let M := originalRegularModel_verticalPositiveTwist
      C hregular hdim x v hx N hN
    Module.Finite (𝓞 K)
      (HR (baseHom (i ≫ C.f)) ((Scheme.Modules.pullback i).obj M) q) := by
  haveI : Module.Finite (𝓞 K)
      (HR (baseHom C.f)
        (ArithCoh.DRR.Divisor.restrictQuot
          (originalVerticalComponentImmersion C x v hx)
          (originalRegularModel_verticalPositiveTwist
            C hregular hdim x v hx N hN)) q) :=
    originalRegularModel_verticalOriginalSupportedHq_finite
      C hregular hdim x v hx N hN q
  exact Module.Finite.equiv
    (originalRegularModel_verticalOriginalComponentH_linearEquiv
      C hregular hdim x v hx N hN q)

/-- The q=1 specialisation preserves exactly the
potentially NONZERO H¹ of the original proper component. -/
theorem originalRegularModel_verticalOriginalComponentH1_finite
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    let i := originalVerticalComponentImmersion C x v hx
    let M := originalRegularModel_verticalPositiveTwist
      C hregular hdim x v hx N hN
    Module.Finite (𝓞 K)
      (HR (baseHom (i ≫ C.f)) ((Scheme.Modules.pullback i).obj M) 1) :=
  originalRegularModel_verticalOriginalComponentHq_finite
    C hregular hdim x v hx N hN 1

end ArithCoh.Faltings.Calculus
