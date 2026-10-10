import RequestProject.Parshin.PicardNodeWeierstrass.SquarefreeFraction
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
# Picard discriminant: fractions obeying the quadratic integral equation

The actual discriminant `W^2 - 4s` is squarefree by the checked formal
derivative theorem; the coefficient power-series ring is a UFD over
a principal domain. This specializes the common squarefree-denominator
lemma to the *real* Picard quadratic node.

No normality of the node or assumed trace/norm model enters this statement.
-/
set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PicardNodeWeierstrass

open PicardInvariantNormalization2

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- A rational formal series b satisfying b^2*(W^2-4s) in R[[W]]
actually lies in R[[W]]. This is the needed arithmetic core of the
quadratic-order trace/norm proof, valid for all node thicknesses at
odd tame primes. -/
theorem picard_discriminant_fraction_integral
    (s : R) (hs : s ≠ 0) (h2 : IsUnit (2 : R))
    (b : FractionRing (PowerSeries R))
    (hb : ∃ z : PowerSeries R,
        b ^ 2 * algebraMap (PowerSeries R) (FractionRing (PowerSeries R))
          (nodeDiscriminant s) =
          algebraMap (PowerSeries R) (FractionRing (PowerSeries R)) z) :
    ∃ a : PowerSeries R,
      algebraMap (PowerSeries R) (FractionRing (PowerSeries R)) a = b := by
  letI : GCDMonoid (PowerSeries R) :=
    UniqueFactorizationMonoid.toGCDMonoid (PowerSeries R)
  exact squarefree_fraction_denominator
    (nodeDiscriminant s) (nodeDiscriminant_squarefree s hs h2) b hb

end ArithCoh.Parshin.PicardNodeWeierstrass
