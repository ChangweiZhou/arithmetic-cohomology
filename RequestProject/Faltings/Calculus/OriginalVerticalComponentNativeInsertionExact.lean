module

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentNativeSubscheme
public import RequestProject.DRR.Divisor.TwistTensorCore
public import RequestProject.DRR.Divisor.InsertionSupportedQuotient
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# The actual original vertical insertion has a native short exact sequence

Let i : C_v ⟶ X be the original component immersion, I=i.ker, and
j : I.subscheme ⟶ X the literal closed subscheme of that SAME ideal.
The previous native comparison proves an ISO C_v ≅ I.subscheme OVER X,
and, definitionally, I.toModules = immersionIdealSheaf j with the SAME
inclusion into O_X.

For the genuine vertical positive twist M=N(C_v), the DRR generic
twistDownIdealTensorIso j M identifies twistDown j M with
I.toModules ⊗ M. The earlier inverse-cocycle cancellation identifies
that exact tensor sheaf with N. Thus N is the actual kernel of the
restriction-unit M ⟶ j_*j^*M.

The DRR closed-immersion unit-epi and supported-cokernel theorems can
therefore be applied to this ORIGINAL vertical component without
assuming that C_v is finite flat over Spec(O_K). In particular the
restriction quotient is NOT assigned vanishing H^1.

At source level we also define the kernel-induced vertical insertion;
the comparison with the separately defined tensor-inclusion map
is tracked as an exact normalization question (not assumed).

No Lean/Lake/kernel compilation or CI acceptance in this iteration.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
  NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- Identify the ACTUAL kernel of the native restriction
M → j_*j^*M with N, for the original component ideal
I=i.ker and the actual positive twist M=N(C_v). -/
noncomputable def originalRegularModel_verticalNativeNegativeTwistIso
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
    ArithCoh.DRR.Divisor.twistDown j M ≅ N := by
  let I := (originalVerticalComponentImmersion C x v hx).ker
  let j := I.subschemeι
  let M := originalRegularModel_verticalPositiveTwist
    C hregular hdim x v hx N hN
  have hM : LocallyRankOne M :=
    originalRegularModel_verticalPositiveTwist_locallyRankOne
      C hregular hdim x v hx N hN
  exact (ArithCoh.DRR.Divisor.twistDownIdealTensorIso j M hM).symm ≪≫
    originalRegularModel_verticalPositiveTwist_cancelNative
      C hregular hdim x v hx N hN

/-- Actual native insertion N ⟶ N(C_v), the kernel inclusion of
the original scheme-theoretic component restriction, transported
through the proved inverse-cocycle cancellation iso. -/
noncomputable def originalRegularModel_verticalNativeKernelInsertion
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    N ⟶ originalRegularModel_verticalPositiveTwist
      C hregular hdim x v hx N hN := by
  let I := (originalVerticalComponentImmersion C x v hx).ker
  let j := I.subschemeι
  let M := originalRegularModel_verticalPositiveTwist
    C hregular hdim x v hx N hN
  exact (originalRegularModel_verticalNativeNegativeTwistIso
      C hregular hdim x v hx N hN).inv ≫
    (ArithCoh.DRR.Divisor.insertionSequence j M).f

/-- Unlike the horizontal finite-flat RR theorem, this is merely the
genuine exact sheaf insertion sequence for the native original
vertical closed subscheme; it does NOT kill component H¹. -/
theorem originalRegularModel_verticalNativeInsertion_shortExact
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
    (ArithCoh.DRR.Divisor.insertionSequence j M).ShortExact := by
  let I := (originalVerticalComponentImmersion C x v hx).ker
  let j := I.subschemeι
  let M := originalRegularModel_verticalPositiveTwist
    C hregular hdim x v hx N hN
  letI : IsClosedImmersion j := inferInstance
  have hM : LocallyRankOne M :=
    originalRegularModel_verticalPositiveTwist_locallyRankOne
      C hregular hdim x v hx N hN
  have hEpi : Epi ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M) :=
    ArithCoh.DRR.Divisor.closedImmersion_unit_epi j M hM
  exact ShortComplex.ShortExact.mk'
    (ShortComplex.kernelSequence_exact
      ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M))
    (inferInstance)
    hEpi

/-- The quotient of the ORIGINAL native vertical insertion kernel
is precisely the genuine supported sheaf j_*j^*M. Its H¹ is
left untouched and must be included in the arithmetic RR comparison. -/
noncomputable def originalRegularModel_verticalNativeSupportedQuotientIso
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
    cokernel (ArithCoh.DRR.Divisor.insertionSequence j M).f ≅
      ArithCoh.DRR.Divisor.restrictQuot j M := by
  let I := (originalVerticalComponentImmersion C x v hx).ker
  let j := I.subschemeι
  let M := originalRegularModel_verticalPositiveTwist
    C hregular hdim x v hx N hN
  letI : IsClosedImmersion j := inferInstance
  have hM : LocallyRankOne M :=
    originalRegularModel_verticalPositiveTwist_locallyRankOne
      C hregular hdim x v hx N hN
  exact ArithCoh.DRR.Divisor.insertionSupportedQuotientIso j M hM

end ArithCoh.Faltings.Calculus
