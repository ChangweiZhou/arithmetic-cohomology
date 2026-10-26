module

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentTensorNormalization

/-!
# Faltings' original vertical insertion: the two canonical maps coincide

There are two independently constructed honest maps N ⟶ N(C_v):
(1) inverse of the original ideal-tensor cancellation followed by
    the literal inclusion I.toModulesι : I.toModules ⟶ O_X;
(2) the kernel inclusion in DRR's actual restriction unit for the
    native closed subscheme defined by I = i.ker, transported to N
    through the original tensor-cancellation iso.

The preceding sheaf tensor normalization proves that these are EXACTLY
the same morphism, because both have the original multiplication by
I's inclusion on genuine pure section tensors. No quotient-map
isomorphism or numerical correction is assumed.

Consequently the existing short exact row whose source is N has
its first arrow equal to the explicitly defined ideal-normalized
canonical inclusion, including over bad-reduction vertical components.
The supported quotient still carries its genuine H¹; no cohomological
vanishing or arithmetic RR formula is inferred here.

SOURCE ONLY: Lean/Mathlib compilation and kernel checking not performed.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
  NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The tensor-inclusion positive insertion and the original
closed-immersion kernel insertion are the SAME sheaf morphism,
not merely isomorphic images or equal Picard classes. -/
theorem originalRegularModel_verticalCanonicalInsertion_eq_nativeKernelInsertion
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    originalRegularModel_verticalCanonicalInsertion
      C hregular hdim x v hx N hN =
    originalRegularModel_verticalNativeKernelInsertion
      C hregular hdim x v hx N hN := by
  let I := (originalVerticalComponentImmersion C x v hx).ker
  let j := I.subschemeι
  let M := originalRegularModel_verticalPositiveTwist
    C hregular hdim x v hx N hN
  let c := originalRegularModel_verticalPositiveTwist_cancelNative
    C hregular hdim x v hx N hN
  have hM : LocallyRankOne M :=
    originalRegularModel_verticalPositiveTwist_locallyRankOne
      C hregular hdim x v hx N hN
  let e := ArithCoh.DRR.Divisor.twistDownIdealTensorIso j M hM
  have hm :
      originalRegularModel_verticalIdealTensorInclusion
        C hregular hdim x v hx N hN =
        e.hom ≫ (ArithCoh.DRR.Divisor.insertionSequence j M).f :=
    originalNativeIdeal_tensorInclusion_eq_kernelInclusion I M hM
  change c.inv ≫
    originalRegularModel_verticalIdealTensorInclusion
      C hregular hdim x v hx N hN =
    (e.symm ≪≫ c).inv ≫
      (ArithCoh.DRR.Divisor.insertionSequence j M).f
  rw [hm]
  simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc]

/-- The left arrow in the genuine original vertical short exact
row is literally the original ideal-normalized inclusion.
This is the exact comparison needed before using its long exact
cohomology sequence for arithmetic Riemann–Roch. -/
theorem originalRegularModel_verticalOriginalExactRow_f_eq_canonical
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalRegularModel_verticalOriginalExactRow
      C hregular hdim x v hx N hN).f =
    originalRegularModel_verticalCanonicalInsertion
      C hregular hdim x v hx N hN := by
  change originalRegularModel_verticalNativeKernelInsertion
    C hregular hdim x v hx N hN =
      originalRegularModel_verticalCanonicalInsertion
        C hregular hdim x v hx N hN
  exact (originalRegularModel_verticalCanonicalInsertion_eq_nativeKernelInsertion
    C hregular hdim x v hx N hN).symm

end ArithCoh.Faltings.Calculus
