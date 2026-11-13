import RequestProject.Faltings.Calculus.ForwardVerticalFibreStalkArtinian
import Mathlib.RingTheory.Ideal.Maps

/-!
# Faltings §2: the FIRST direction of the missing geometric stalk-kernel equation

The remaining H×V obstruction, for a genuine closed horizontal Cartier
immersion E->X and vertical fibre X_v->X, is

  ker(O_{E,e}->O_{E_v,z}) = image(I_v(x)->O_{E,e}).

It is essential NOT to assume the desired equality. Here we
prove its first direction DIRECTLY from the commutative square of
REAL schemes:

           E_v ----> X_v
            |          |
            v          v
            E --------> X.

The generic algebra lemma says that if a square of ring
homomorphisms commutes, then the image of the first vertical
kernel is contained in the second. It uses only the definition
of ideal `RingHom.ker`, `Ideal.map` and the commutation equation.

We then prove the actual geometric square COMMUTES: this is
the `pullback.lift_fst` identity from the original base-change
morphism in ForwardHorizontalVerticalLocalIdeals, combined with
the literal W->E->X triangle already in the original project.

After applying `Scheme.Hom.stalkMap_comp` and transporting
the shared original surface point, this yields

  image(I_v(x)->O_E,e)
    ⊆ ker(O_E,e->O_Ev,z)

as a source-geometric theorem, not a hypothesis. This is
strictly less than the desired equality: the REVERSE inclusion
requires right exactness of the actual affine/sheaf pullback
(or the pinned tensor quotient equivalence proven separately
in ForwardVerticalTensorKernel).

There are no assumptions of length finiteness, numerical
intersection, global Green normalization, Riemann-Roch or
Noether. WIP Lean code; pinned compiler/kernel receipt pending.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

/-- A real commutative ring square sends the kernel of its
left/down map into the kernel of its right/down map. This is
proved from elementwise ring-map commutation, not supplied
as an equality of intersection multiplicities. -/
theorem ringHom_map_kernel_le_kernel_of_square
    {A B C D : Type*}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (f : A →+* B) (g : B →+* D)
    (h : A →+* C) (k : C →+* D)
    (hsquare : g.comp f = k.comp h) :
    (RingHom.ker h).map f ≤ RingHom.ker g := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  change g (f a) = 0
  have hval : g (f a) = k (h a) :=
    congrArg (fun φ : A →+* D => φ a) hsquare
  have hzero : h a = 0 := ha
  rw [hval, hzero, map_zero]

variable {K : Type} [Field K] [NumberField K]

/-- The original fibre-product comparison is a COMMUTATIVE
scheme morphism diagram, derived from the universal property
of the actual horizontal/vertical scheme fibre. -/
theorem originalHorizontalVertical_fibreSquare_comm
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) :
    originalHorizontalVerticalMeetingToVerticalFibre C E v ≫
        C.f.fiberι v =
      originalHorizontalVerticalMeetingImmersion C E v := by
  unfold originalHorizontalVerticalMeetingToVerticalFibre
  simp [Scheme.Hom.fiberι, originalHorizontalVerticalMeetingImmersion]

/-- The original horizontal/vertical fibre square implies the
Genuine ONE-SIDED kernel inclusion on the original scheme stalks.
The `ringHom_map_kernel_le_kernel_of_square` theorem provides
the algebraic step, and the scheme fibre identity supplies its
commutation proof (there is no supplied `hsquare` parameter). -/
theorem originalHorizontalVertical_localVerticalImage_le_fibreKernel
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K)))
    (z : originalHorizontalVerticalMeetingScheme C E v) :
    (originalHorizontalVertical_localVerticalIdeal C E v z).map
        ((E.ι.stalkMap ((E.ι ≫ C.f).fiberι v z)).hom) ≤
      RingHom.ker (((E.ι ≫ C.f).fiberι v).stalkMap z).hom := by
  let e : E.D := (E.ι ≫ C.f).fiberι v z
  let zV : C.f.fiber v :=
    originalHorizontalVerticalMeetingToVerticalFibre C E v z
  let hpt : C.f.fiberι v zV = E.ι e :=
    originalHorizontalVerticalMeeting_verticalPoint C E v z
  let f : C.X.presheaf.stalk (E.ι e) →+* E.D.presheaf.stalk e :=
    (E.ι.stalkMap e).hom
  let g : E.D.presheaf.stalk e →+*
      (originalHorizontalVerticalMeetingScheme C E v).presheaf.stalk z :=
    ((E.ι ≫ C.f).fiberι v).stalkMap z |>.hom
  let h : C.X.presheaf.stalk (E.ι e) →+*
      (C.f.fiber v).presheaf.stalk zV :=
    hpt ▸ (C.f.fiberι v).stalkMap zV |>.hom
  let k : (C.f.fiber v).presheaf.stalk zV →+*
      (originalHorizontalVerticalMeetingScheme C E v).presheaf.stalk z :=
    (originalHorizontalVerticalMeetingToVerticalFibre C E v).stalkMap z |>.hom
  have hTriangle :
      ((E.ι ≫ C.f).fiberι v ≫ E.ι) =
        (originalHorizontalVerticalMeetingToVerticalFibre C E v ≫
          C.f.fiberι v) := by
    rw [originalHorizontalVertical_fibreSquare_comm]
    rfl
  have hComm : g.comp f = k.comp h := by
    have hstalk :=
      congrArg (fun p :
        originalHorizontalVerticalMeetingScheme C E v ⟶ C.X =>
        (p.stalkMap z).hom) hTriangle
    simp only [Scheme.Hom.stalkMap_comp, CommRingCat.hom_comp] at hstalk
    simpa only [f, g, h, k, e, zV, hpt] using hstalk
  change (RingHom.ker h).map f ≤ RingHom.ker g
  exact ringHom_map_kernel_le_kernel_of_square f g h k hComm

end ArithCoh.Faltings.Calculus
