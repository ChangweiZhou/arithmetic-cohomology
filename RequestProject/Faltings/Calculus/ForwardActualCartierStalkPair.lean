import RequestProject.Faltings.Calculus.ForwardGenericDisjointCartierSupport
import RequestProject.Faltings.Calculus.ForwardGeometricCartierPairing

/-!
# Faltings 1984 §2: ACTUAL Cartier ideal stalks, not a supplied ideal table

The §2 intrinsic finite intersection kernel currently accepts a
`Prime → (z : W) → Ideal(O_{X,x_z})` table of ideal stalks.
For two ACTUAL relative effective Cartier divisors
E,F : DRR.Divisor.RelEffCartierDivisor C.f, these ideals should not
be another geometric premise:

  I_E(z) = ker(O_{X,x_z} → O_{E,e_z})
  I_F(z) = ker(O_{X,x_z} → O_{F,f_z}).

The original scheme morphisms E.ι and F.ι already induce these
LOCAL RING MAPS. The actual intersection W=E.D ×_X F.D
comes with its genuine projections e_z,f_z and ensures their
images in X coincide by the pullback identity.

This source constructs both kernel ideals directly from those
original stalk maps. It then evaluates the correct finite/Green
arithmetic intersection using their ACTUAL ideal sum, with no
arbitrarily chosen local Cartier equations or even arbitrary
ideal-stalk assignment.

The index of intersection points is finite by the newly derived
GENERIC-DISJOINTNESS theorem: it is not a separate Fintype or
topological-dimension premise. The divisor-label index is the
literal two-point type Fin 2, not arbitrary pretend height-one
primes of X.

This covers the off-diagonal meeting of TWO existing finite-flat
Cartier divisors, not a global Weil-to-Cartier identification.
The diagonal self-intersection and archimedean Green metric
remain independent inputs, exactly as Faltings requires.

Narrow Lean draft, not yet kernel checked.
-/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry NumberField CategoryTheory CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.DRR.Divisor
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The two original Cartier subscheme projections send a meeting
point to the SAME point of the arithmetic surface. This is
derived from the categorical pullback, not a supplied identification. -/
theorem originalCartierMeeting_second_point_eq
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (z : originalCartierIntersectionScheme C E F) :
    F.ι (pullback.snd E.ι F.ι z) =
      originalCartierIntersectionImmersion C E F z := by
  have h := pullback.condition E.ι F.ι
  have h2 := congrArg (fun f : originalCartierIntersectionScheme C E F ⟶ C.X => f z) h
  simp only [Scheme.Hom.comp_apply] at h2
  unfold originalCartierIntersectionImmersion
  simp only [Scheme.Hom.comp_apply]
  exact h2.symm

/-- The first actual Cartier local divisor ideal is literally the
kernel of the original E.ι map on local rings at the meeting point. -/
noncomputable def originalCartierMeeting_firstStalkIdeal
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (z : originalCartierIntersectionScheme C E F) :
    Ideal (C.X.presheaf.stalk
      (originalCartierIntersectionImmersion C E F z)) :=
  RingHom.ker (E.ι.stalkMap (pullback.fst E.ι F.ι z)).hom

/-- Same construction for F, with the residue/local-ring target
transported by the ACTUAL pullback-point equality above. -/
noncomputable def originalCartierMeeting_secondStalkIdeal
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (z : originalCartierIntersectionScheme C E F) :
    Ideal (C.X.presheaf.stalk
      (originalCartierIntersectionImmersion C E F z)) := by
  let I : Ideal (C.X.presheaf.stalk
      (F.ι (pullback.snd E.ι F.ι z))) :=
    RingHom.ker (F.ι.stalkMap (pullback.snd E.ι F.ι z)).hom
  exact (originalCartierMeeting_second_point_eq C E F z) ▸ I

/-- A TWO-label intrinsic ideal chart, completely constructed from
actual Cartier immersion stalk kernels — no independent I_p(z)
argument is supplied. -/
noncomputable def originalCartierMeeting_twoStalkIdeals
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (p : Fin 2)
    (z : originalCartierIntersectionScheme C E F) :
    Ideal (C.X.presheaf.stalk
      (originalCartierIntersectionImmersion C E F z)) :=
  if p = 0 then originalCartierMeeting_firstStalkIdeal C E F z
  else originalCartierMeeting_secondStalkIdeal C E F z

/-- Fully ORIGINAL off-diagonal numerical Cartier/Green kernel:
actual two ideal stalks and actual finite crossing points, no
chosen finite point index and no chosen local generators. -/
noncomputable def originalCartierMeeting_actualTwoPrimeKernel
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (hGeneric : originalCartierMeetingGenericDisjoint C E F)
    (selfFinite : Fin 2 → ℝ)
    (green : Fin 2 → Fin 2 → NumberField.InfinitePlace K → ℝ) :
    Fin 2 → Fin 2 → ℝ := by
  letI : Finite (originalCartierIntersectionScheme C E F) :=
    originalCartierMeeting_finite_of_genericDisjoint C E F hGeneric
  letI : Fintype (originalCartierIntersectionScheme C E F) :=
    Fintype.ofFinite _
  exact schemeCartierIdealResidueTotalKernel C.X
    (originalCartierIntersectionImmersion C E F)
    (originalCartierMeeting_twoStalkIdeals C E F)
    selfFinite green

/-- Reciprocity of the ACTUAL off-diagonal intersection of E,F,
using ideal-sum commutativity and the genuine Green symmetry input.
No numeric intersection pairing symmetry is a premise. -/
theorem originalCartierMeeting_actualTwoPrimeKernel_symm
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (hGeneric : originalCartierMeetingGenericDisjoint C E F)
    (selfFinite : Fin 2 → ℝ)
    (green : Fin 2 → Fin 2 → NumberField.InfinitePlace K → ℝ)
    (hGreen : ∀ p q w, green p q w = green q p w)
    (p q : Fin 2) :
    originalCartierMeeting_actualTwoPrimeKernel C E F hGeneric
        selfFinite green p q =
      originalCartierMeeting_actualTwoPrimeKernel C E F hGeneric
        selfFinite green q p := by
  letI : Finite (originalCartierIntersectionScheme C E F) :=
    originalCartierMeeting_finite_of_genericDisjoint C E F hGeneric
  letI : Fintype (originalCartierIntersectionScheme C E F) :=
    Fintype.ofFinite _
  change schemeCartierIdealResidueTotalKernel C.X
      (originalCartierIntersectionImmersion C E F)
      (originalCartierMeeting_twoStalkIdeals C E F)
      selfFinite green p q =
    schemeCartierIdealResidueTotalKernel C.X
      (originalCartierIntersectionImmersion C E F)
      (originalCartierMeeting_twoStalkIdeals C E F)
      selfFinite green q p
  exact schemeCartierIdealResidueTotalKernel_symm C.X
    (originalCartierIntersectionImmersion C E F)
    (originalCartierMeeting_twoStalkIdeals C E F)
    selfFinite green hGreen p q

/-- The finite-prime two-component full Arakelov pairing from ACTUAL
Cartier ideal stalks and intersection point support is symmetric.
There is no free local ideal table, finite point index or
intersection-symmetry hypothesis. -/
theorem originalCartierMeeting_actualTwoPrimePairing_symm
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (hGeneric : originalCartierMeetingGenericDisjoint C E F)
    (selfFinite : Fin 2 → ℝ)
    (green : Fin 2 → Fin 2 → NumberField.InfinitePlace K → ℝ)
    (hGreen : ∀ p q w, green p q w = green q p w)
    (degree : Fin 2 → ℝ)
    (D T : FormalArakelovDivisor (Fin 2) (NumberField.InfinitePlace K)) :
    arakelovPairingReverse
      (originalCartierMeeting_actualTwoPrimeKernel C E F hGeneric
        selfFinite green) degree D T =
    arakelovPairingReverse
      (originalCartierMeeting_actualTwoPrimeKernel C E F hGeneric
        selfFinite green) degree T D := by
  exact arakelovPairingReverse_symm
    (originalCartierMeeting_actualTwoPrimeKernel C E F hGeneric
      selfFinite green)
    degree
    (originalCartierMeeting_actualTwoPrimeKernel_symm C E F hGeneric
      selfFinite green hGreen)
    D T

end ArithCoh.Faltings.Calculus
