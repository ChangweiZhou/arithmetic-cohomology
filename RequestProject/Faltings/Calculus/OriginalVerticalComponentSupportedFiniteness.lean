module

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentH2Vanishing
public import RequestProject.ProjectiveFiniteness.ArithmeticCurve
public import RequestProject.PNCohomology.LESFiniteness
public import RequestProject.DRR.Divisor.ClosedUnitEpi
public import RequestProject.TwistGeneration.KernelLinearSequences
public import RequestProject.SerreLambda.ArithmeticAmplitudeRegression

/-!
# FINITE H^q of the actual native vertical supported quotient

The original vertical component is a proper curve, NOT a finite-flat
horizontal divisor. Its supported quotient can carry genuine H¹.

Instead of rebuilding finite-field Serre/coherent-finiteness theory, use
the already built original sheaf exact row and the DRR/PNCohomology
Noetherian long-exact-sequence finiteness theorem.

Both ends of the original native kernel row are genuine LINES on the
same original arithmetic surface:
  twistDown(j, N(C_v)) ≅ N and N(C_v).
Thus their H^q are finite O_K-modules in every degree by the existing
arithmeticCurve_Hq_finite. The middle cohomology exact sequence now
implies H^q(X, j_* j^* N(C_v)) is finite in ALL degrees, including 0
and 1. It does NOT imply H¹ is zero.

Then the existing base-linear closed-immersion comparison identifies
these finite modules with the actual native component's H^q.

The only substantive inputs are explicit original model regularity,
the same original i.ker inversion proved in prior source, and a
locally rank-one N. No supplied H¹=0, no finite-flat divisor and
no supplied cohomology finiteness records for the quotient.

SOURCE ONLY: not Lean/Lake/kernel/CI certified.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
  NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SheafCoh ArithCoh.TwistGeneration
open ArithCoh.ProjectiveFiniteness ArithCoh.SerreLambda

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The actual cohomology on the support of the true original
component is a finite O_K-module in EVERY degree. This follows
from the long exact sheaf cohomology sequence of the real
closed-immersion restriction unit, not from any H¹ vanishing. -/
theorem originalRegularModel_verticalNativeSupportedHq_finite
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) (q : ℕ) :
    let I := (originalVerticalComponentImmersion C x v hx).ker
    let j := I.subschemeι
    let M := originalRegularModel_verticalPositiveTwist
      C hregular hdim x v hx N hN
    Module.Finite (𝓞 K)
      (HR (baseHom C.f) (ArithCoh.DRR.Divisor.restrictQuot j M) q) := by
  let I := (originalVerticalComponentImmersion C x v hx).ker
  let j := I.subschemeι
  let M := originalRegularModel_verticalPositiveTwist
    C hregular hdim x v hx N hN
  let f := (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M
  letI : IsClosedImmersion j := inferInstance
  have hM : LocallyRankOne M :=
    originalRegularModel_verticalPositiveTwist_locallyRankOne
      C hregular hdim x v hx N hN
  let e : ArithCoh.DRR.Divisor.twistDown j M ≅ N :=
    originalRegularModel_verticalNativeNegativeTwistIso
      C hregular hdim x v hx N hN
  have hKer : LocallyRankOne (ArithCoh.DRR.Divisor.twistDown j M) :=
    locallyRankOne_of_iso e hN
  letI : Epi f := ArithCoh.DRR.Divisor.closedImmersion_unit_epi j M hM
  have hS := ArithCoh.TwistGeneration.abelianKernelSequence_shortExact f
  let φ := baseHom C.f
  have hfirst : ∀ n : ℕ,
      Module.Finite (𝓞 K)
        (HR φ (ArithCoh.DRR.Divisor.twistDown j M) n) :=
    fun n => arithmeticCurve_Hq_finite C _
      (localFrames_of_locallyRankOne _ hKer) n
  have hmiddle : ∀ n : ℕ, Module.Finite (𝓞 K) (HR φ M n) :=
    fun n => arithmeticCurve_Hq_finite C M
      (localFrames_of_locallyRankOne M hM) n
  exact finite_H_X₃_of_short_exact hS
    (baseAction φ (ArithCoh.DRR.Divisor.twistDown j M))
    (baseAction φ M)
    (baseAction φ (ArithCoh.DRR.Divisor.restrictQuot j M))
    (fun r => module_baseAct_naturality φ (kernel.ι f) r)
    (fun r => module_baseAct_naturality φ f r)
    ⊤ hfirst hmiddle q

/-- The native supported sheaf H⁰ is finite. This is not a
horizontal norm line / finite-flat condition. -/
theorem originalRegularModel_verticalNativeSupportedH0_finite
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    let I := (originalVerticalComponentImmersion C x v hx).ker
    let j := I.subschemeι
    let M := originalRegularModel_verticalPositiveTwist
      C hregular hdim x v hx N hN
    Module.Finite (𝓞 K)
      (HR (baseHom C.f) (ArithCoh.DRR.Divisor.restrictQuot j M) 0) :=
  originalRegularModel_verticalNativeSupportedHq_finite
    C hregular hdim x v hx N hN 0

/-- H¹ of the same native proper vertical component remains present,
but is a finitely generated O_K-module. No H¹=0 assumption. -/
theorem originalRegularModel_verticalNativeSupportedH1_finite
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    let I := (originalVerticalComponentImmersion C x v hx).ker
    let j := I.subschemeι
    let M := originalRegularModel_verticalPositiveTwist
      C hregular hdim x v hx N hN
    Module.Finite (𝓞 K)
      (HR (baseHom C.f) (ArithCoh.DRR.Divisor.restrictQuot j M) 1) :=
  originalRegularModel_verticalNativeSupportedHq_finite
    C hregular hdim x v hx N hN 1

/-- The IDENTICAL finite O_K-cohomology statement on the native
component itself, via the existing all-degree linear equivalence. -/
theorem originalRegularModel_verticalNativeComponentHq_finite
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) (q : ℕ) :
    let I := (originalVerticalComponentImmersion C x v hx).ker
    let j := I.subschemeι
    let M := originalRegularModel_verticalPositiveTwist
      C hregular hdim x v hx N hN
    Module.Finite (𝓞 K)
      (HR (baseHom (j ≫ C.f)) ((Scheme.Modules.pullback j).obj M) q) := by
  haveI : Module.Finite (𝓞 K)
    (HR (baseHom C.f)
      (ArithCoh.DRR.Divisor.restrictQuot
        ((originalVerticalComponentImmersion C x v hx).ker.subschemeι)
        (originalRegularModel_verticalPositiveTwist
          C hregular hdim x v hx N hN)) q) :=
    originalRegularModel_verticalNativeSupportedHq_finite
      C hregular hdim x v hx N hN q
  exact Module.Finite.equiv
    (originalRegularModel_verticalNativeSupportedH_linearEquiv
      C hregular hdim x v hx N hN q)

end ArithCoh.Faltings.Calculus
