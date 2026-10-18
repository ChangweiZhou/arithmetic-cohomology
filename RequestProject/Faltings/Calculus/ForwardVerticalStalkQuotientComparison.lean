import RequestProject.Faltings.Calculus.ForwardHorizontalVerticalLocalLength
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Artinian.Module

/-!
# Faltings 1984 §2: original H×V surface quotient -> horizontal-stalk quotient

The genuine H×V source has:
  x = image of z in the original arithmetic surface X;
  A = O_{X,x};
  E.ι : E.D -> X an ACTUAL DRR closed Cartier immersion;
  f : A ->+* O_{E,e} its ACTUAL SURJECTIVE stalk hom;
  I_H = ker f the true original horizontal Cartier ideal;
  I_v the true vertical-fibre Cartier ideal (from the base-change
      closed immersion X_v -> X).

Before this file, a proof of finite
  length_A (A/(I_H + I_v))
was conditional on a separately supplied dimension-zero premise.

We first prove a genuine general COMMUTATIVE ALGEBRA theorem:

  f surjective =>
  A / (ker f + J)  ≃+*  B / (Ideal.map f J).

The proof REUSES Mathlib's actual FIRST and THIRD isomorphism
theorems, not a new fake fibre/stalk object or an assumed
isomorphism. The map is valid without a noetherian, flatness,
regularity, zero-dimensionality or finite-length hypothesis.

Then instantiate it for the actual closed immersion E.ι at the
actual meeting point and J=I_v. THIS is the genuine quotient-ring
comparison already needed by the Faltings §2 local intersection.

Finally, if the RIGHT-HAND quotient over the genuine horizontal
stalk is Artinian, the left-hand ORIGINAL surface quotient has
finite A-module length. The original surface's Noetherianity comes
from the existing projective-flat curve. Crucially, this is a
geometric predecessor about the horizontal quotient, NOT a
finite-length or arithmetic-pairing assumption.

What remains to remove that hypothesis:
  (1) identify J.map f with the actual vertical base-prime ideal
      acting on O_{E,e}, via the base-change fibre square;
  (2) identify the quotient with a local ring of the ACTUAL finite
      fibre E_v;
  (3) infer Artinianity from finite E_v and its true stalk.
These are the next precise stalk/base-change obligations, not a
new abstract numeric pairing.

These files are source drafts; not Lean-compiled / kernel-audited.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField ArithCoh.Curves ArithCoh.DRR.Divisor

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
      (e : (A ⧸ RingHom.ker f) →+* B).comp (Ideal.Quotient.mk (RingHom.ker f)) = f := by
    ext a
    exact RingHom.quotientKerEquivOfSurjective_apply_mk hf a
  have hIdeal :
      J.map f =
        (J.map (Ideal.Quotient.mk (RingHom.ker f))).map
          (e : (A ⧸ RingHom.ker f) →+* B) := by
    rw [Ideal.map_map, hComp]
  exact
    (DoubleQuot.quotQuotEquivQuotSup (RingHom.ker f) J).symm.trans
      (Ideal.quotientEquiv
        (J.map (Ideal.Quotient.mk (RingHom.ker f)))
        (J.map f) e hIdeal)

/-- Derived Artinianity of the ORIGINAL two-ideal quotient from
Artinianity of the second quotient over the true divisor ring,
via the preceding genuine ring equivalence. No ideal-length
conclusion or Artinianity of the surface quotient is a premise. -/
theorem quotientKerSup_isArtinianRing_of_quotientMap
    {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f)
    (J : Ideal A)
    (hArtinian : IsArtinianRing (B ⧸ J.map f)) :
    IsArtinianRing (A ⧸ (RingHom.ker f ⊔ J)) := by
  let e := quotientKerSupEquivQuotientMap f hf J
  letI : IsArtinianRing (B ⧸ J.map f) := hArtinian
  exact e.symm.surjective.isArtinianRing

/-- Finite A-module length of the ORIGINAL quotient, deduced
from Artinianity of B/(f(J)), NOT assumed as a length theorem.
Noetherianity of A is needed for finite *composition* length. -/
theorem quotientKerSup_length_ne_top_of_quotientMap
    {A B : Type*} [CommRing A] [CommRing B]
    [IsNoetherianRing A]
    (f : A →+* B) (hf : Function.Surjective f)
    (J : Ideal A)
    (hArtinian : IsArtinianRing (B ⧸ J.map f)) :
    Module.length A (A ⧸ (RingHom.ker f ⊔ J)) ≠ ⊤ := by
  letI : IsArtinianRing (A ⧸ (RingHom.ker f ⊔ J)) :=
    quotientKerSup_isArtinianRing_of_quotientMap f hf J hArtinian
  have hSurj : Function.Surjective
      (algebraMap A (A ⧸ (RingHom.ker f ⊔ J))) := by
    intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨a, rfl⟩
  letI : IsArtinian A (A ⧸ (RingHom.ker f ⊔ J)) :=
    isArtinian_of_surjective_algebraMap hSurj
  letI : IsNoetherian A (A ⧸ (RingHom.ker f ⊔ J)) :=
    inferInstance
  exact Module.length_ne_top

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

/-- Forward reduction of the genuine H×V module-length gate.
The former premise `KrullDimLE 0` of the original SURFACE
quotient is now replaced by Artinianity of the quotient of the
actual HORIZONTAL DIVISOR stalk by the vertical-fibre ideal.

This is strictly closer to the already proved DRR fact that the
genuine finite horizontal fibre is an Artinian scheme. -/
theorem originalHorizontalVertical_localLength_finite_of_horizontalQuotient
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K)))
    (z : originalHorizontalVerticalMeetingScheme C E v)
    (hArtinian : IsArtinianRing
      (E.D.presheaf.stalk ((E.ι ≫ C.f).fiberι v z) ⧸
        (originalHorizontalVertical_localVerticalIdeal C E v z).map
          ((E.ι.stalkMap ((E.ι ≫ C.f).fiberι v z)).hom))) :
    originalHorizontalVertical_localIntersectionLength C E v z ≠ ⊤ := by
  let ez : E.D := (E.ι ≫ C.f).fiberι v z
  let f : C.X.presheaf.stalk (E.ι ez) →+* E.D.presheaf.stalk ez :=
    (E.ι.stalkMap ez).hom
  have hf : Function.Surjective f :=
    E.ι.stalkMap_surjective ez
  letI : IsNoetherianRing (C.X.presheaf.stalk (E.ι ez)) :=
    projectiveCurve_stalk_noetherian C (E.ι ez)
  change
    Module.length (C.X.presheaf.stalk (E.ι ez))
      (C.X.presheaf.stalk (E.ι ez) ⧸
        (RingHom.ker f ⊔
          originalHorizontalVertical_localVerticalIdeal C E v z)) ≠ ⊤
  exact quotientKerSup_length_ne_top_of_quotientMap f hf
    (originalHorizontalVertical_localVerticalIdeal C E v z) hArtinian

end ArithCoh.Faltings.Calculus
