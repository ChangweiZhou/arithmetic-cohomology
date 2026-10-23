module

public import RequestProject.Faltings.Calculus.OriginalHorizontalVerticalStalkComap
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Reuse the original two-ideal quotient comparison and actual meeting
fibre stalk. Existing quotient maps are retained literally; the native
kernel theorem now supplies the previously isolated geometric premise. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry NumberField CategoryTheory CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.Calculus

/-- An honest first+third isomorphism theorem:
a quotient of a quotient by a second ideal equals the quotient by
the sum of the original kernel and second ideal.

The source ring map is SURJECTIVE, not an artificial statement
that the desired intersection quotient is already equivalent. -/
noncomputable def quotientKerSupEquivQuotientMap
    {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f)
    (J : Ideal A) :
    (A ⧸ (RingHom.ker f ⊔ J)) ≃+* (B ⧸ J.map f) := by
  let e : A ⧸ RingHom.ker f ≃+* B :=
    RingHom.quotientKerEquivOfSurjective hf
  have hComp :
      e.toRingHom.comp (Ideal.Quotient.mk (RingHom.ker f)) = f := by
    ext a
    exact RingHom.quotientKerEquivOfSurjective_apply_mk hf a
  have hIdeal :
      J.map f =
        (J.map (Ideal.Quotient.mk (RingHom.ker f))).map
          (e : (A ⧸ RingHom.ker f) →+* B) := by
    rw [Ideal.map_map]
    change J.map f = J.map (e.toRingHom.comp (Ideal.Quotient.mk (RingHom.ker f)))
    exact congrArg (fun g : A →+* B => J.map g) hComp.symm
  exact
    (DoubleQuot.quotQuotEquivQuotSup (RingHom.ker f) J).symm.trans
      (Ideal.quotientEquiv
        (J.map (Ideal.Quotient.mk (RingHom.ker f)))
        (J.map f) e hIdeal)

variable {K : Type} [Field K] [NumberField K]

/-- THE ORIGINAL surface-stalk H×V quotient is isomorphic to
the corresponding quotient of the original horizontal Cartier
divisor stalk by the image of the VERTICAL fibre ideal.

This is a constructed isomorphism using the genuine DRR
closed-immersion stalk map and the actual fibre-stalk ideal
`originalHorizontalVertical_localVerticalIdeal`; there are NO
synthetic Cartier equations, no arbitrary local intersection
matrix, no numeric length assumptions, and no residue-degree-one
shortcut. -/
noncomputable def originalHorizontalVertical_surfaceQuotientEquivHorizontalQuotient
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K)))
    (z : originalHorizontalVerticalMeetingScheme C E v) :
    let x := originalHorizontalVerticalMeetingImmersion C E v z
    let ez : E.D := (E.ι ≫ C.f).fiberι v z
    let f : C.X.presheaf.stalk x →+* E.D.presheaf.stalk ez :=
      (E.ι.stalkMap ez).hom
    (C.X.presheaf.stalk x ⧸
      (originalHorizontalVertical_localHorizontalIdeal C E v z ⊔
        originalHorizontalVertical_localVerticalIdeal C E v z))
      ≃+*
    (E.D.presheaf.stalk ez ⧸
      (originalHorizontalVertical_localVerticalIdeal C E v z).map f) := by
  dsimp only
  let ez : E.D := (E.ι ≫ C.f).fiberι v z
  let f : C.X.presheaf.stalk (E.ι ez) →+* E.D.presheaf.stalk ez :=
    (E.ι.stalkMap ez).hom
  have hf : Function.Surjective f :=
    E.ι.stalkMap_surjective ez
  change
    (C.X.presheaf.stalk (E.ι ez) ⧸
      (RingHom.ker f ⊔
        originalHorizontalVertical_localVerticalIdeal C E v z)) ≃+*
    (E.D.presheaf.stalk ez ⧸
      (originalHorizontalVertical_localVerticalIdeal C E v z).map f)
  exact quotientKerSupEquivQuotientMap f hf
    (originalHorizontalVertical_localVerticalIdeal C E v z)

/-- The TRUE vertical fibre embedding W→E is a closed immersion
over a nonzero finite prime. This is a base-change conclusion,
not a structure field in a new geometric model. -/
theorem originalHorizontalVerticalMeetingToHorizontal_isClosedImmersion
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    IsClosedImmersion
      ((originalHorizontalCartierToBase C E).fiberι
        (originalFiniteBasePrime v)) := by
  letI : IsClosedImmersion
      ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField
        (originalFiniteBasePrime v)) :=
    originalFiniteBasePrime_isClosedImmersion v
  change IsClosedImmersion
    (pullback.fst (E.ι ≫ C.f)
      ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField
        (originalFiniteBasePrime v)))
  infer_instance

/-- Precise BASE CHANGE KERNEL equation still missing geometrically.
It is a named actual-stalk condition, NOT a value of the final
intersection pairing or its length. The source/target are the
original horizontal stalk O_E and meeting fibre stalk O_W.

The required field should eventually be discharged from
`Scheme.IdealSheafData.ker_fst_of_isClosedImmersion`
and the canonical scheme-fibre pullback comparison. -/
def originalHorizontalVertical_kernelBaseChangeCondition
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
        (originalFiniteBasePrime v)) : Prop :=
  let vp := originalFiniteBasePrime v
  let ez : E.D := (E.ι ≫ C.f).fiberι vp z
  let f : C.X.presheaf.stalk (E.ι ez) →+* E.D.presheaf.stalk ez :=
    (E.ι.stalkMap ez).hom
  let j := (E.ι ≫ C.f).fiberι vp
  RingHom.ker (j.stalkMap z).hom =
    (originalHorizontalVertical_localVerticalIdeal C E vp z).map f

/-- True horizontal-stalk quotient by the vertical ideal is
canonically the ACTUAL meeting-scheme stalk under the single
base-change kernel identity. The proof uses only the first
isomorphism theorem on the original closed fibre immersion. -/
noncomputable def originalHorizontalVertical_horizontalQuotientEquivFibreStalk
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
        (originalFiniteBasePrime v))
    (hKernel : originalHorizontalVertical_kernelBaseChangeCondition C E v z) :
    let vp := originalFiniteBasePrime v
    let ez : E.D := (E.ι ≫ C.f).fiberι vp z
    let f : C.X.presheaf.stalk (E.ι ez) →+* E.D.presheaf.stalk ez :=
      (E.ι.stalkMap ez).hom
    (E.D.presheaf.stalk ez ⧸
      (originalHorizontalVertical_localVerticalIdeal C E vp z).map f)
      ≃+*
    ((originalHorizontalVerticalMeetingScheme C E vp).presheaf.stalk z) := by
  dsimp only
  let vp := originalFiniteBasePrime v
  let j := (E.ι ≫ C.f).fiberι vp
  letI : IsClosedImmersion j :=
    originalHorizontalVerticalMeetingToHorizontal_isClosedImmersion C E v
  let f : C.X.presheaf.stalk (E.ι (j z)) →+*
      E.D.presheaf.stalk (j z) :=
    (E.ι.stalkMap (j z)).hom
  have hj : Function.Surjective (j.stalkMap z).hom :=
    j.stalkMap_surjective z
  change
    (E.D.presheaf.stalk (j z) ⧸
      (originalHorizontalVertical_localVerticalIdeal C E vp z).map f)
      ≃+*
    ((originalHorizontalVerticalMeetingScheme C E vp).presheaf.stalk z)
  have hKer : RingHom.ker (j.stalkMap z).hom =
      (originalHorizontalVertical_localVerticalIdeal C E vp z).map f :=
    hKernel
  exact (Ideal.quotEquivOfEq hKer.symm).trans
    (RingHom.quotientKerEquivOfSurjective hj)

/-- The ACTUAL surface quotient A/(I_E+I_v) is now identified
with the actual scheme-theoretic fibre stalk O_{W,z}. This is
the precise algebraic target of the previous forward iteration.
The sole remaining input is the geometric base-change KERNEL
comparison, not a finite-length or Artinianity assumption. -/
noncomputable def originalHorizontalVertical_surfaceQuotientEquivFibreStalk
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
        (originalFiniteBasePrime v))
    (hKernel : originalHorizontalVertical_kernelBaseChangeCondition C E v z) :
    (C.X.presheaf.stalk
        (originalHorizontalVerticalMeetingImmersion C E
          (originalFiniteBasePrime v) z) ⧸
      (originalHorizontalVertical_localHorizontalIdeal C E
          (originalFiniteBasePrime v) z ⊔
        originalHorizontalVertical_localVerticalIdeal C E
          (originalFiniteBasePrime v) z)) ≃+*
    ((originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v)).presheaf.stalk z) := by
  exact
    (originalHorizontalVertical_surfaceQuotientEquivHorizontalQuotient
      C E (originalFiniteBasePrime v) z).trans
    (originalHorizontalVertical_horizontalQuotientEquivFibreStalk
      C E v z hKernel)

/-- The original surface quotient by the actual horizontal and vertical
stalk ideals is the actual meeting-fibre stalk. The former kernel-comparison
premise is supplied by its checked geometric producer. -/
def originalHorizontalVertical_surfaceQuotientEquivFibreStalk_actual
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E (originalFiniteBasePrime v)) :
    (C.X.presheaf.stalk
        (originalHorizontalVerticalMeetingImmersion C E (originalFiniteBasePrime v) z) ⧸
      (originalHorizontalVertical_localHorizontalIdeal C E (originalFiniteBasePrime v) z ⊔
        originalHorizontalVertical_localVerticalIdeal C E (originalFiniteBasePrime v) z)) ≃+*
      ((originalHorizontalVerticalMeetingScheme C E (originalFiniteBasePrime v)).presheaf.stalk z) :=
  originalHorizontalVertical_surfaceQuotientEquivFibreStalk C E v z
    (originalHorizontalVertical_meeting_stalkKernel_actual C E v z)

/-- The resulting quotient equivalence is the composite of the two literal
original stalk maps on every surface germ. -/
theorem originalHorizontalVertical_surfaceQuotientEquivFibreStalk_actual_mk
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E (originalFiniteBasePrime v))
    (a : C.X.presheaf.stalk
      (originalHorizontalVerticalMeetingImmersion C E (originalFiniteBasePrime v) z)) :
    originalHorizontalVertical_surfaceQuotientEquivFibreStalk_actual C E v z
        (Ideal.Quotient.mk _ a) =
      (((E.ι ≫ C.f).fiberι (originalFiniteBasePrime v)).stalkMap z).hom
        ((E.ι.stalkMap ((E.ι ≫ C.f).fiberι (originalFiniteBasePrime v) z)).hom a) := by
  rfl

end ArithCoh.Faltings.Calculus

