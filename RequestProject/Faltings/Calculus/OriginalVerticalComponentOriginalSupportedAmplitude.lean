module

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentOriginalDeterminantClass

/-!
# Actual original vertical supported quotient has cohomological amplitude [0,1]

The original component C_v is a genuine proper curve over k(v),
NOT a finite-flat horizontal divisor. The previous geometric proof
shows H^q(C_v,L)=0 only for q>=2, using the original projective
fibre's two-affine cover and actual closed-immersion cohomology
transport. H¹(C_v,L) is NOT set to zero.

The literal quotient i_*i^* N(C_v) of the ORIGINAL component,
as a module sheaf on the original arithmetic surface,
therefore has H^q=0 for q>=2, with H⁰ and H¹ finite O_K
modules as proved in the preceding exact-sequence finiteness join.

This is the correct cohomological range for the PROPER vertical
component, rather than horizontal-finite-flat [0,0].

These are source-level declarations with unexecuted axiom probes.
No Lean/kernel/CI acceptance is claimed.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
  NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- Cohomological amplitude [0,1] of the literal original
vertical component's ACTUAL supported quotient. The proof
uses the existing H^q(C_v,L) vanishing for q>=2, with the
original closed-immersion cohomology equivalence. -/
theorem originalRegularModel_verticalOriginalSupportedHq_subsingleton
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (q : ℕ) (hq : 2 ≤ q) :
    let i := originalVerticalComponentImmersion C x v hx
    let M := originalRegularModel_verticalPositiveTwist
      C hregular hdim x v hx N hN
    Subsingleton (HR (baseHom C.f)
      (ArithCoh.DRR.Divisor.restrictQuot i M) q) := by
  let i := originalVerticalComponentImmersion C x v hx
  let M := originalRegularModel_verticalPositiveTwist
    C hregular hdim x v hx N hN
  have hM : LocallyRankOne M :=
    originalRegularModel_verticalPositiveTwist_locallyRankOne
      C hregular hdim x v hx N hN
  have hPull : LocallyRankOne ((Scheme.Modules.pullback i).obj M) :=
    pullback_locallyRankOne i M hM
  have hC : Subsingleton
      (HR (baseHom (i ≫ C.f)) ((Scheme.Modules.pullback i).obj M) q) :=
    originalVerticalComponent_Hq_subsingleton_of_locallyRankOne
      C x v hx ((Scheme.Modules.pullback i).obj M) hPull q hq
  exact (originalRegularModel_verticalOriginalComponentH_linearEquiv
    C hregular hdim x v hx N hN q).toEquiv.subsingleton_congr.mpr hC

/-- Degree 2 of the true original supported quotient vanishes,
whereas its H¹ is retained with no vanishing claim. -/
theorem originalRegularModel_verticalOriginalSupportedH2_subsingleton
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
    Subsingleton (HR (baseHom C.f)
      (ArithCoh.DRR.Divisor.restrictQuot i M) 2) :=
  originalRegularModel_verticalOriginalSupportedHq_subsingleton
    C hregular hdim x v hx N hN 2 (by omega)

end ArithCoh.Faltings.Calculus
