module

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentOriginalSupportedH01
public import RequestProject.DRR.Divisor.CurveCrossEffect

/-!
# ORIGINAL vertical component: determinant CLASS insertion, H¹ retained

The preceding source identifies the supported quotient of the
actual native ideal-defined component j with the supported quotient
of the LITERAL original vertical component i : C_v ⟶ X
by an isomorphism of O_X-module sheaves over the SAME surface.

Both original H⁰ and H¹ cohomology modules are now finite over O_K,
from the existing exact cohomology sequence, and the line M=N(C_v)
has a genuine determinant Picard class.

The donor modDet_congr transports the native determinant class to
the literal original supported quotient. Combining this with the
previous source vertical six-term determinant-class identity yields:

  λ_X(N(C_v)) = λ_X(N) ·
    (Det_{O_K} H⁰(C_v, N(C_v)|_{C_v}))
      · (Det_{O_K} H¹(C_v, N(C_v)|_{C_v}))⁻¹

as a Pic(O_K)-class. H¹ is NOT deleted or forced to vanish.

This IS NOT the arithmetic degree, metric normalization, finite
residue-field logarithmic length, component adjunction, or
full Faltings arithmetic RR. The determinant class of a finite
torsion module retains Picard-class information but is insufficient
by itself to recover the logarithmic torsion Euler increment.

Source-only; no Lean/Lake/kernel/CI receipt.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
  NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The exact determinant-of-cohomology Picard class for
the LITERAL original vertical component's supported sheaf,
including its potentially nonzero H¹. No native ideal-defined
component survives in this target definition. -/
noncomputable def originalRegularModel_verticalOriginalSupportedLambda
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    CommRing.Pic (𝓞 K) := by
  let i := originalVerticalComponentImmersion C x v hx
  let M := originalRegularModel_verticalPositiveTwist
    C hregular hdim x v hx N hN
  let Q := ArithCoh.DRR.Divisor.restrictQuot i M
  letI : Module.Finite (𝓞 K) (HR (baseHom C.f) Q 0) :=
    originalRegularModel_verticalOriginalSupportedHq_finite
      C hregular hdim x v hx N hN 0
  letI : Module.Finite (𝓞 K) (HR (baseHom C.f) Q 1) :=
    originalRegularModel_verticalOriginalSupportedHq_finite
      C hregular hdim x v hx N hN 1
  exact ArithCoh.DRR.sheafLambdaClass K (baseAction (baseHom C.f) Q) ⊤

/-- The sheaf isomorphism over the original arithmetic surface
identifies the determinant-class contribution of the native
component with that of the LITERAL original component,
without pretending their restriction-unit maps are
definitionally equal. -/
theorem originalRegularModel_verticalSupportedLambda_native_eq_original
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    originalRegularModel_verticalNativeSupportedLambda
      C hregular hdim x v hx N hN =
    originalRegularModel_verticalOriginalSupportedLambda
      C hregular hdim x v hx N hN := by
  let i := originalVerticalComponentImmersion C x v hx
  let j := i.ker.subschemeι
  let M := originalRegularModel_verticalPositiveTwist
    C hregular hdim x v hx N hN
  let Qj := ArithCoh.DRR.Divisor.restrictQuot j M
  let Qi := ArithCoh.DRR.Divisor.restrictQuot i M
  let φ := baseHom C.f
  letI : Module.Finite (𝓞 K) (HR φ Qj 0) :=
    originalRegularModel_verticalNativeSupportedH0_finite
      C hregular hdim x v hx N hN
  letI : Module.Finite (𝓞 K) (HR φ Qj 1) :=
    originalRegularModel_verticalNativeSupportedH1_finite
      C hregular hdim x v hx N hN
  letI : Module.Finite (𝓞 K) (HR φ Qi 0) :=
    originalRegularModel_verticalOriginalSupportedHq_finite
      C hregular hdim x v hx N hN 0
  letI : Module.Finite (𝓞 K) (HR φ Qi 1) :=
    originalRegularModel_verticalOriginalSupportedHq_finite
      C hregular hdim x v hx N hN 1
  change ArithCoh.DRR.sheafLambdaClass K (baseAction φ Qj) ⊤ =
      ArithCoh.DRR.sheafLambdaClass K (baseAction φ Qi) ⊤
  unfold ArithCoh.DRR.sheafLambdaClass
  rw [ArithCoh.DRR.modDet_congr K
        (originalRegularModel_verticalOriginalSupportedH_linearEquiv
          C hregular hdim x v hx N hN 0),
      ArithCoh.DRR.modDet_congr K
        (originalRegularModel_verticalOriginalSupportedH_linearEquiv
          C hregular hdim x v hx N hN 1)]

/-- Reverse gap-5 class insertion for the literal original
vertical component C_v. This derives from the exact original
ideal insertion and the existing six-term determinant donor.
The original H¹(C_v, N(C_v)|_{C_v}) factor is explicitly retained. -/
theorem originalRegularModel_verticalPositiveTwist_originalLambdaClass
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    curveLambda C
      (originalRegularModel_verticalPositiveTwist
        C hregular hdim x v hx N hN)
      (originalRegularModel_verticalPositiveTwist_locallyRankOne
        C hregular hdim x v hx N hN) =
      curveLambda C N hN *
        originalRegularModel_verticalOriginalSupportedLambda
          C hregular hdim x v hx N hN := by
  rw [originalRegularModel_verticalPositiveTwist_lambdaClass
    C hregular hdim x v hx N hN,
    originalRegularModel_verticalSupportedLambda_native_eq_original
      C hregular hdim x v hx N hN]

end ArithCoh.Faltings.Calculus
