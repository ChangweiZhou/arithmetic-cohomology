module

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentSupportedFiniteness
public import RequestProject.SerreLambda.ArithmeticAmplitude
public import RequestProject.DRR.Divisor.SheafLambdaExact
public import RequestProject.DRR.Divisor.CurveCrossEffect

/-!
# Genuine original vertical insertion: determinant PICARD-CLASS identity

The previous source constructs the literal short exact original
vertical insertion and proves finite O_K-cohomology of its
actual supported quotient, retaining BOTH H⁰ and H¹.

The previously developed full arithmetic-amplitude theorem
SerreLambda.arithmetic_HR_subsingleton gives H²(X,L)=0
for any genuine line on the arithmetic surface, without a
P¹ embedding restriction. We use it on the actual negative twist
twistDown(j,N(C_v)) ≅ N. Then the existing DRR six-term
SheafLambdaExact donor gives

 λ(N(C_v)) = λ(N) ·
   [Det H⁰(j,j* N(C_v)) · (Det H¹(j,j* N(C_v)))⁻¹]

as a Pic(O_K)-class.

This is the genuine proper-vertical-component class formula:
the H¹ term is present, not erased as in the horizontal
finite-flat-divisor case.

IMPORTANT BOUNDARY: a Picard-class equality is NOT the
arithmetically metrized determinant, logarithmic residue
torsion length, numerical vertical intersection, or full
Faltings RR. No such conclusion is made here.

All prior Cartier and insertion theorems used as imports,
as well as these new results, remain SOURCE ONLY until
Lean/Lake/kernel certification. No finite-flat-horizontal
hypothesis or new abstract determinant algebra is introduced.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.TwistGeneration ArithCoh.ProjectiveFiniteness
open ArithCoh.SerreLambda ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The actual supported quotient determinant-of-cohomology
Picard class. Both H⁰ and H¹ of the proper original vertical
component appear, using established all-degree finiteness.
This is NOT a horizontal finite-flat norm-line determinant. -/
noncomputable def originalRegularModel_verticalNativeSupportedLambda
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
  let I := (originalVerticalComponentImmersion C x v hx).ker
  let j := I.subschemeι
  let M := originalRegularModel_verticalPositiveTwist
    C hregular hdim x v hx N hN
  let Q := ArithCoh.DRR.Divisor.restrictQuot j M
  letI : Module.Finite (𝓞 K) (HR (baseHom C.f) Q 0) :=
    originalRegularModel_verticalNativeSupportedH0_finite
      C hregular hdim x v hx N hN
  letI : Module.Finite (𝓞 K) (HR (baseHom C.f) Q 1) :=
    originalRegularModel_verticalNativeSupportedH1_finite
      C hregular hdim x v hx N hN
  exact ArithCoh.DRR.sheafLambdaClass K (baseAction (baseHom C.f) Q) ⊤

/-- The original vertical arithmetic-CURVE positive insertion
has an unconditional DET-OF-COHOMOLOGY CLASS formula.
H¹ of the proper component is kept with exponent -1;
no horizontal H¹=0 or finite-flatness is used. -/
theorem originalRegularModel_verticalPositiveTwist_lambdaClass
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
        originalRegularModel_verticalNativeSupportedLambda
          C hregular hdim x v hx N hN := by
  let I := (originalVerticalComponentImmersion C x v hx).ker
  let j := I.subschemeι
  let M := originalRegularModel_verticalPositiveTwist
    C hregular hdim x v hx N hN
  let Q := ArithCoh.DRR.Divisor.restrictQuot j M
  let f := (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M
  letI : IsClosedImmersion j := inferInstance
  have hM : LocallyRankOne M :=
    originalRegularModel_verticalPositiveTwist_locallyRankOne
      C hregular hdim x v hx N hN
  let e : ArithCoh.DRR.Divisor.twistDown j M ≅ N :=
    originalRegularModel_verticalNativeNegativeTwistIso
      C hregular hdim x v hx N hN
  have hD : LocallyRankOne (ArithCoh.DRR.Divisor.twistDown j M) :=
    locallyRankOne_of_iso e hN
  letI : Epi f := ArithCoh.DRR.Divisor.closedImmersion_unit_epi j M hM
  have hS := ArithCoh.TwistGeneration.abelianKernelSequence_shortExact f
  let φ := baseHom C.f
  letI : Module.Finite (𝓞 K) (HR φ (ArithCoh.DRR.Divisor.twistDown j M) 0) :=
    arithmeticCurve_Hq_finite C _ (localFrames_of_locallyRankOne _ hD) 0
  letI : Module.Finite (𝓞 K) (HR φ (ArithCoh.DRR.Divisor.twistDown j M) 1) :=
    arithmeticCurve_Hq_finite C _ (localFrames_of_locallyRankOne _ hD) 1
  letI : Module.Finite (𝓞 K) (HR φ M 0) :=
    arithmeticCurve_Hq_finite C M (localFrames_of_locallyRankOne M hM) 0
  letI : Module.Finite (𝓞 K) (HR φ M 1) :=
    arithmeticCurve_Hq_finite C M (localFrames_of_locallyRankOne M hM) 1
  letI : Module.Finite (𝓞 K) (HR φ Q 0) :=
    originalRegularModel_verticalNativeSupportedH0_finite
      C hregular hdim x v hx N hN
  letI : Module.Finite (𝓞 K) (HR φ Q 1) :=
    originalRegularModel_verticalNativeSupportedH1_finite
      C hregular hdim x v hx N hN
  have h2 : Subsingleton (HR φ (ArithCoh.DRR.Divisor.twistDown j M) 2) :=
    arithmetic_HR_subsingleton C _ hD 2 (by omega)
  have hclass :=
    ArithCoh.DRR.sheafLambdaClass_exact hS
      (baseAction φ (ArithCoh.DRR.Divisor.twistDown j M))
      (baseAction φ M)
      (baseAction φ Q)
      (fun r => module_baseAct_naturality φ (kernel.ι f) r)
      (fun r => module_baseAct_naturality φ f r)
      ⊤ K h2
  have hiso : curveLambda C (ArithCoh.DRR.Divisor.twistDown j M) hD =
      curveLambda C N hN :=
    curveLambda_congr C e hD hN
  calc
    curveLambda C M hM =
      curveLambda C (ArithCoh.DRR.Divisor.twistDown j M) hD *
        originalRegularModel_verticalNativeSupportedLambda
          C hregular hdim x v hx N hN := by
            simpa only [curveLambda, lambdaClass,
              originalRegularModel_verticalNativeSupportedLambda] using hclass
    _ = curveLambda C N hN *
      originalRegularModel_verticalNativeSupportedLambda
        C hregular hdim x v hx N hN := by rw [hiso]

end ArithCoh.Faltings.Calculus
