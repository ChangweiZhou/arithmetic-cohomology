import RequestProject.Faltings.Calculus.ForwardHorizontalVerticalLocalIdeals
import RequestProject.Faltings.Calculus.FiniteCartierIntersectionArtinian
import Mathlib.Data.ENat.Basic

/-!
# Faltings 1984 §2: genuine H×V length and residue-weighted local sum

From original horizontal divisor E and base place v the preceding
module built:
  W := (E.ι ≫ C.f).fiber v, a source-geometric FINITE set of points,
  I_E(z) := ker(O_{X,x_z} → O_{E,e_z}),
  I_v(z) := ker(O_{X,x_z} → O_{X_v,v_z}).

The original LOCAL intersection quotient is therefore
  Q_z := O_{X,x_z} / (I_E(z)+I_v(z)),
with module length initially valued in ℕ∞.

This file reuses the existing Artinian/Noetherian argument from
FiniteCartierIntersectionArtinian but removes its special
two-EQUATION presentation: it proves finite module length for ANY
quotient A/I with Krull dimension zero over a Noetherian ring.

It then applies this to the genuine H×V kernels on the ACTUAL
projective arithmetic surface. The local Noetherian hypothesis is
already PRODUCED by ForwardProjectiveNoetherianStalk; the finiteness
of the point set W is already PRODUCED by DRR's true finite morphism.

The only remaining LOCAL predecessor is
  Ring.KrullDimLE 0 (O_{X,x_z}/(I_E(z)+I_v(z))).
This is a meaningful scheme-theoretic proper-intersection condition,
NOT an assumed finite length or intersection multiplicity.
The canonical fibre-stalk/quotient comparison needed to derive it
unconditionally remains open and is explicitly documented.

The displayed arithmetic contribution is the finite sum of true
integer quotient lengths weighted by log #kappa(x_z), with the
independent geometric finite-residue-field condition visible.
In particular ENat.toNat is NEVER used as a finiteness substitute.

No metric, Arakelov pairing, Riemann-Roch, Hodge or Noether formula
is assumed. WIP Lean source; focused compilation/kernel audit pending.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField ArithCoh.Curves ArithCoh.DRR.Divisor
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- Genuine module finite length from a zero-dimensional quotient,
for an ARBITRARY IDEAL — not just the two-generator Cartier form.
Derived via Mathlib's Noetherian-zero-dimension => Artinian
theorem, with restriction of scalars through the actual quotient. -/
theorem originalIdealQuotient_length_ne_top_of_zeroDim
    (A : Type*) [CommRing A] [IsNoetherianRing A]
    (I : Ideal A)
    (hDim : Ring.KrullDimLE 0 (A ⧸ I)) :
    Module.length A (A ⧸ I) ≠ ⊤ := by
  letI : Ring.KrullDimLE 0 (A ⧸ I) := hDim
  haveI : IsNoetherianRing (A ⧸ I) := inferInstance
  haveI : IsArtinianRing (A ⧸ I) :=
    IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  have hQuotient : Function.Surjective
      (algebraMap A (A ⧸ I)) := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨a, rfl⟩
  haveI : IsArtinian A (A ⧸ I) :=
    isArtinian_of_surjective_algebraMap hQuotient
  haveI : IsNoetherian A (A ⧸ I) := inferInstance
  exact Module.length_ne_top

/-- Specialize the generic ideal-quotient theorem to the TWO ACTUAL
H×V immersion-stalk kernels at one original meeting point. The
Noetherian ambient local ring is constructed from source projectivity. -/
theorem originalHorizontalVertical_localLength_finite_of_zeroDim
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K)))
    (z : originalHorizontalVerticalMeetingScheme C E v)
    (hDim : Ring.KrullDimLE 0
      (C.X.presheaf.stalk
        (originalHorizontalVerticalMeetingImmersion C E v z) ⧸
       (originalHorizontalVertical_localHorizontalIdeal C E v z ⊔
        originalHorizontalVertical_localVerticalIdeal C E v z))) :
    originalHorizontalVertical_localIntersectionLength C E v z ≠ ⊤ := by
  letI : IsNoetherianRing
      (C.X.presheaf.stalk
        (originalHorizontalVerticalMeetingImmersion C E v z)) :=
    projectiveCurve_stalk_noetherian C
      (originalHorizontalVerticalMeetingImmersion C E v z)
  exact originalIdealQuotient_length_ne_top_of_zeroDim
    (C.X.presheaf.stalk
      (originalHorizontalVerticalMeetingImmersion C E v z))
    (originalHorizontalVertical_localHorizontalIdeal C E v z ⊔
      originalHorizontalVertical_localVerticalIdeal C E v z) hDim

/-- The natural-number multiplicity obtained from the actual
ℕ∞-valued intersection length is CORRECT whenever the original
local quotient is zero-dimensional. No `toNat(⊤)=0` issue. -/
theorem originalHorizontalVertical_localLength_toNat_correct
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K)))
    (z : originalHorizontalVerticalMeetingScheme C E v)
    (hDim : Ring.KrullDimLE 0
      (C.X.presheaf.stalk
        (originalHorizontalVerticalMeetingImmersion C E v z) ⧸
        (originalHorizontalVertical_localHorizontalIdeal C E v z ⊔
         originalHorizontalVertical_localVerticalIdeal C E v z))) :
    originalHorizontalVertical_localIntersectionLength C E v z =
      ((originalHorizontalVertical_localIntersectionLength C E v z).toNat : ℕ∞) := by
  exact ((ENat.coe_toNat_eq_self).mpr
    (originalHorizontalVertical_localLength_finite_of_zeroDim
      C E v z hDim)).symm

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

/-- A conditioned geometric acceptance gate for the above local
contribution: the module-length arithmetic coefficients are
CORRECT finite natural lengths and residue fields are finite.

No output equality about Faltings RR or arithmetic pairing is
assumed. The conclusion is pointwise finite-quotient length; it
justifies using toNat in the displayed finite sum. -/
theorem originalHorizontalVertical_finiteContribution_lengths_valid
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
          (originalHorizontalVerticalMeetingImmersion C E v z)))) :
    ∀ z : originalHorizontalVerticalMeetingScheme C E v,
      originalHorizontalVertical_localIntersectionLength C E v z ≠ ⊤ := by
  intro z
  exact originalHorizontalVertical_localLength_finite_of_zeroDim
    C E v z (hZeroDim z)

end ArithCoh.Faltings.Calculus
