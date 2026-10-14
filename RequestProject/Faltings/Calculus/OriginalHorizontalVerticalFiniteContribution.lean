module

public import RequestProject.Faltings.Calculus.OriginalHorizontalVerticalLocalLength
public import RequestProject.Faltings.Calculus.OriginalHorizontalVerticalResidueFields
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The existing original finite H×V contribution, with its actual
geometric input proofs supplied by the checked stalk/length/residue chain. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry NumberField ArithCoh.Curves ArithCoh.DRR.Divisor
open scoped BigOperators
namespace ArithCoh.Faltings.Calculus
variable {K : Type} [Field K] [NumberField K]

/-- The genuine source finite divisor has finite fibres by Mathlib,
so its vertical-place meeting is an Artinian scheme, including at
places of bad reduction. No `topologicalKrullDim` or generic
disjointness is a premise. -/
theorem originalHorizontalVerticalMeeting_finite
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) :
    Finite (originalHorizontalVerticalMeetingScheme C E v) := by
  letI : IsFinite (originalHorizontalCartierToBase C E) :=
    originalHorizontalCartierToBase_isFinite C E
  letI : IsArtinianScheme
      (originalHorizontalVerticalMeetingScheme C E v) := inferInstance
  infer_instance

/-- The ACTUAL residue-field cardinality at a scheme point x.
For the source's finite intersection points, this quotient field
must be finite; otherwise Nat.card returns zero, so this
construction is used only with an explicit finite-residue witness. -/
noncomputable def surfacePointResidueCard
    (X : Scheme) (x : X) : ℕ :=
  Nat.card (X.presheaf.stalk x ⧸
    IsLocalRing.maximalIdeal (X.presheaf.stalk x))

/-- Actual arithmetic H×V finite contribution:
sum over the GEOMETRICALLY FINITE fibre E_v, with local
quotient lengths of the ORIGINAL horizontal and vertical immersion
ideal stalks, weighted by log #kappa(x_z).

This is a defined source-shaped number, not the assertion that the
global intersection pairing already agrees with it.
The two source-geometric checks (zero-dimensionality of the
local quotients and finite residue fields) are REQUIRED PARAMETERS
of this definition. It cannot be invoked with infinite local
module length or non-finite surface residue fields. -/
noncomputable def originalHorizontalVertical_finiteContribution
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K)))
    (hZeroDim : ∀ z : originalHorizontalVerticalMeetingScheme C E v,
      Ring.KrullDimLE 0
        (C.X.presheaf.stalk
          (originalHorizontalVerticalMeetingImmersion C E v z) ⧸
         (originalHorizontalVertical_localHorizontalIdeal C E v z ⊔
          originalHorizontalVertical_localVerticalIdeal C E v z)))
    (hResidueFinite : ∀ z : originalHorizontalVerticalMeetingScheme C E v,
      Finite (C.X.presheaf.stalk
        (originalHorizontalVerticalMeetingImmersion C E v z) ⧸
        IsLocalRing.maximalIdeal (C.X.presheaf.stalk
          (originalHorizontalVerticalMeetingImmersion C E v z)))) : ℝ := by
  letI : Finite (originalHorizontalVerticalMeetingScheme C E v) :=
    originalHorizontalVerticalMeeting_finite C E v
  letI : Fintype (originalHorizontalVerticalMeetingScheme C E v) :=
    Fintype.ofFinite _
  exact ∑ z : originalHorizontalVerticalMeetingScheme C E v,
    ((originalHorizontalVertical_localIntersectionLength C E v z).toNat : ℝ) *
      Real.log
        (surfacePointResidueCard C.X
          (originalHorizontalVerticalMeetingImmersion C E v z) : ℝ)

/-- The actual local quotient is zero-dimensional, through the checked
original fibre-stalk equivalence and the fibre's derived Artinianity. -/
theorem originalHorizontalVertical_localQuotient_zeroDim_actual
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E (originalFiniteBasePrime v)) :
    Ring.KrullDimLE 0
      (C.X.presheaf.stalk
        (originalHorizontalVerticalMeetingImmersion C E (originalFiniteBasePrime v) z) ⧸
        (originalHorizontalVertical_localHorizontalIdeal C E (originalFiniteBasePrime v) z ⊔
          originalHorizontalVertical_localVerticalIdeal C E (originalFiniteBasePrime v) z)) := by
  let A := C.X.presheaf.stalk
    (originalHorizontalVerticalMeetingImmersion C E (originalFiniteBasePrime v) z)
  let I : Ideal A :=
    originalHorizontalVertical_localHorizontalIdeal C E (originalFiniteBasePrime v) z ⊔
      originalHorizontalVertical_localVerticalIdeal C E (originalFiniteBasePrime v) z
  let e : (A ⧸ I) ≃+*
      (originalHorizontalVerticalMeetingScheme C E (originalFiniteBasePrime v)).presheaf.stalk z :=
    originalHorizontalVertical_surfaceQuotientEquivFibreStalk_actual C E v z
  letI : IsArtinianRing
      ((originalHorizontalVerticalMeetingScheme C E (originalFiniteBasePrime v)).presheaf.stalk z) :=
    originalHorizontalVerticalMeeting_stalk_isArtinian C E v z
  letI : IsArtinianRing (A ⧸ I) := e.symm.surjective.isArtinianRing
  change Ring.KrullDimLE 0 (A ⧸ I)
  infer_instance

/-- The existing original finite contribution, now with its actual
zero-dimensionality and same-point finite-residue inputs produced.
The original sum, local module length, and log #kappa(x) are unchanged. -/
noncomputable def originalHorizontalVertical_finiteContribution_actual
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : ℝ :=
  originalHorizontalVertical_finiteContribution C E (originalFiniteBasePrime v)
    (originalHorizontalVertical_localQuotient_zeroDim_actual C E v)
    (originalHorizontalVertical_surfaceResidue_finite C E v)

end ArithCoh.Faltings.Calculus
