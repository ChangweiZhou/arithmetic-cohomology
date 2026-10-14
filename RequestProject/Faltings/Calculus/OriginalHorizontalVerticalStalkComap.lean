module

public import RequestProject.Faltings.Calculus.OriginalHorizontalVerticalLocalCore
public import RequestProject.Faltings.Calculus.OriginalVerticalFibreStalkIdeal
public import RequestProject.Faltings.Calculus.IdealSheafStalkComap

/-! Attach the proved ideal pullback/stalk law to the literal original
arithmetic curve, finite horizontal Cartier divisor and vertical prime.
The original meeting morphism and both local ideals are reused unchanged. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry NumberField CategoryTheory
open ArithCoh.Curves ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.Calculus
variable {K : Type} [Field K] [NumberField K]

/-- The exact A1 stalk-comap equation for the original horizontal/vertical
meeting. The surface need not be affine, and no stalk kernel identity is
supplied as a hypothesis. -/
theorem originalHorizontalVertical_stalkComap
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E (originalFiniteBasePrime v)) :
    let vp := originalFiniteBasePrime v
    let ez : E.D := (E.ι ≫ C.f).fiberι vp z
    (((originalVerticalFibreIdealSheaf C v).comap E.ι).ideal
        ⟨⊤, isAffineOpen_top E.D⟩).map (E.D.presheaf.germ ⊤ ez trivial).hom =
      (originalHorizontalVertical_localVerticalIdeal C E vp z).map
        (E.ι.stalkMap ez).hom := by
  let vp := originalFiniteBasePrime v
  let ez : E.D := (E.ι ≫ C.f).fiberι vp z
  let zVertical := originalHorizontalVerticalMeetingToVerticalFibre C E vp z
  letI : IsClosedImmersion (C.f.fiberι vp) :=
    originalVerticalFibre_isClosedImmersion C v
  exact closedImmersion_comap_germ_eq_stalkKernel_image E.ι (C.f.fiberι vp)
    ez zVertical (originalHorizontalVerticalMeeting_verticalPoint C E vp z)

/-- The original meeting-fibre stalk kernel is the image of the original
surface vertical stalk ideal. This discharges the literal kernel equation
consumed by the existing quotient-to-fibre-stalk and finite-length producers. -/
theorem originalHorizontalVertical_meeting_stalkKernel_actual
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E (originalFiniteBasePrime v)) :
    let vp := originalFiniteBasePrime v
    let ez : E.D := (E.ι ≫ C.f).fiberι vp z
    RingHom.ker (((E.ι ≫ C.f).fiberι vp).stalkMap z).hom =
      (originalHorizontalVertical_localVerticalIdeal C E vp z).map
        (E.ι.stalkMap ez).hom := by
  exact (originalVerticalFibreStalk_kernel_verticalIdeal C.f E v z).trans
    (originalHorizontalVertical_stalkComap C E v z)

end ArithCoh.Faltings.Calculus
