import RequestProject.Faltings.Calculus.ForwardProjectiveNoetherianStalk
import RequestProject.Faltings.Calculus.ForwardResidueCorrectedCartier
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Faltings 1984 §2: an actual transversal Cartier intersection has multiplicity one

The preceding forward producer proves finite lengths for isolated intersections
but retains a geometric zero-dimensional quotient hypothesis. Here we close an
important, genuinely geometric special case WITHOUT assuming finite length,
intersection multiplicity, global pairing symmetry or arithmetic RR.

At a genuine point x of the original arithmetic surface, the local ideal
(f,g) can be:
  * the UNIT ideal, when the two divisors do not meet at x; or
  * the MAXIMAL ideal of the local ring, for a reduced transverse intersection.

The first case has length zero. In the second, the quotient is the residue
field as an A-module, hence simple and has Module.length exactly one.
Thus the natural multiplicity in ForwardLocalCartierProducer is literally
zero or one; the correct global arithmetic weight is log #kappa(x), not
log #kappa(v) unless the residue degree is one.

The transverse/disjoint local-ideal dichotomy is a true geometric input,
not a disguised length-one or arithmetic-pairing assumption. We do not
pretend every proper or non-transverse intersection satisfies it.
Diagonal self-intersections remain a separate adjunction/Green obligation.

Narrow source draft: verify with the repo-pinned Lean compiler before acceptance.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField ArithCoh.Curves
open ArithCoh.Mumford.SurfaceCartierIntersection
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]
variable {Prime Z : Type*} [Fintype Prime] [DecidableEq Prime] [Fintype Z]

/-- Length of the actual quotient A/(f,g) is ONE when the equations
generate the maximal ideal in a genuine local ring. It is proved
using the simple-module characterization, not assumed. -/
theorem finiteCartierIntersectionLength_eq_one_of_transverse
    (A : Type*) [CommRing A] [IsLocalRing A]
    (f g : A)
    (hTransverse :
      intersectionIdeal A f g = IsLocalRing.maximalIdeal A) :
    finiteCartierIntersectionLength A f g = 1 := by
  change Module.length A (A ⧸ intersectionIdeal A f g) = 1
  rw [hTransverse, Module.length_eq_one_iff]
  exact isSimpleModule_iff_isCoatom.mpr
    (Ideal.isMaximal_def.mp (IsLocalRing.maximalIdeal.isMaximal A))

/-- The disjoint and reduced-transverse cases have distinct, exact
intersection multiplicities, zero and one. No finiteness premise. -/
theorem finiteCartierIntersectionLength_zero_or_one
    (A : Type*) [CommRing A] [IsLocalRing A]
    (f g : A)
    (hLocal :
      intersectionIdeal A f g = ⊤ ∨
      intersectionIdeal A f g = IsLocalRing.maximalIdeal A) :
    finiteCartierIntersectionLength A f g = 0 ∨
      finiteCartierIntersectionLength A f g = 1 := by
  rcases hLocal with hDisjoint | hTransverse
  · exact Or.inl ((finiteCartierIntersectionLength_eq_zero_iff A f g).mpr hDisjoint)
  · exact Or.inr (finiteCartierIntersectionLength_eq_one_of_transverse
      A f g hTransverse)

/-- The same result is a theorem on the ACTUAL local ring of an
arithmetic scheme X, rather than a synthetic intersection matrix. -/
theorem schemeCartierMultiplicity_eq_one_of_transverse
    (X : Scheme) (point : Z → X)
    (equation : Prime → (z : Z) → X.presheaf.stalk (point z))
    (p q : Prime) (z : Z)
    (hTransverse :
      intersectionIdeal (X.presheaf.stalk (point z))
        (equation p z) (equation q z) =
        IsLocalRing.maximalIdeal (X.presheaf.stalk (point z))) :
    schemeCartierMultiplicity X point equation p q z = 1 := by
  unfold schemeCartierMultiplicity
  change (finiteCartierIntersectionLength (X.presheaf.stalk (point z))
    (equation p z) (equation q z)).toNat = 1
  rw [finiteCartierIntersectionLength_eq_one_of_transverse
      (X.presheaf.stalk (point z)) (equation p z) (equation q z) hTransverse]
  rfl

/-- Away from an intersection the two Cartier equations generate one,
so the original scheme multiplicity is exactly zero. -/
theorem schemeCartierMultiplicity_eq_zero_of_disjoint
    (X : Scheme) (point : Z → X)
    (equation : Prime → (z : Z) → X.presheaf.stalk (point z))
    (p q : Prime) (z : Z)
    (hDisjoint :
      intersectionIdeal (X.presheaf.stalk (point z))
        (equation p z) (equation q z) = ⊤) :
    schemeCartierMultiplicity X point equation p q z = 0 := by
  unfold schemeCartierMultiplicity
  change (finiteCartierIntersectionLength (X.presheaf.stalk (point z))
    (equation p z) (equation q z)).toNat = 0
  rw [(finiteCartierIntersectionLength_eq_zero_iff
      (X.presheaf.stalk (point z)) (equation p z) (equation q z)).mpr hDisjoint]
  rfl

/-- These are the two geometrically meaningful local alternatives at a
point: no common zero, or a reduced transverse intersection. In particular
this derives finiteness of each original quotient without a separate
Noetherian/Artinian hypothesis. -/
theorem schemeCartierMultiplicity_zero_or_one
    (X : Scheme) (point : Z → X)
    (equation : Prime → (z : Z) → X.presheaf.stalk (point z))
    (p q : Prime) (z : Z)
    (hLocal :
      intersectionIdeal (X.presheaf.stalk (point z))
        (equation p z) (equation q z) = ⊤ ∨
      intersectionIdeal (X.presheaf.stalk (point z))
        (equation p z) (equation q z) =
          IsLocalRing.maximalIdeal (X.presheaf.stalk (point z))) :
    schemeCartierMultiplicity X point equation p q z = 0 ∨
      schemeCartierMultiplicity X point equation p q z = 1 := by
  rcases hLocal with hDisjoint | hTransverse
  · exact Or.inl (schemeCartierMultiplicity_eq_zero_of_disjoint
      X point equation p q z hDisjoint)
  · exact Or.inr (schemeCartierMultiplicity_eq_one_of_transverse
      X point equation p q z hTransverse)

/-- In the transverse case the full finite arithmetic local
contribution is exactly log of the ACTUAL residue-field cardinality
of x, with the required residue extension factor already present.
The arithmetic coefficient is DERIVED from the simple-module proof. -/
theorem transverseArithmeticLocalWeight
    (X : Scheme) (point : Z → X)
    (equation : Prime → (z : Z) → X.presheaf.stalk (point z))
    (p q : Prime) (z : Z)
    (hTransverse :
      intersectionIdeal (X.presheaf.stalk (point z))
        (equation p z) (equation q z) =
          IsLocalRing.maximalIdeal (X.presheaf.stalk (point z))) :
    (schemeCartierMultiplicity X point equation p q z : ℝ) *
        Real.log (surfacePointResidueCard X (point z) : ℝ) =
      Real.log (surfacePointResidueCard X (point z) : ℝ) := by
  rw [schemeCartierMultiplicity_eq_one_of_transverse
    X point equation p q z hTransverse]
  norm_num


attribute [local instance] Classical.propDecidable

/-- Explicit finite arithmetic prime-pair formula for a chart where
the original Cartier equations are either disjoint or transverse at
every selected closed point. In the transverse case the coefficient
is EXACTLY log #κ(x), and in the disjoint case it is zero. The
diagonal is deliberately excluded: self-intersections require
adjunction and Green regularization instead of quotient length. -/
theorem schemeResidueFinitePrimeKernel_eq_disjoint_transverse_sum
    (X : Scheme) (point : Z → X)
    (equation : Prime → (z : Z) → X.presheaf.stalk (point z))
    (selfFinite : Prime → ℝ)
    (p q : Prime) (hpq : p ≠ q)
    (hLocal : ∀ z : Z,
      intersectionIdeal (X.presheaf.stalk (point z))
        (equation p z) (equation q z) = ⊤ ∨
      intersectionIdeal (X.presheaf.stalk (point z))
        (equation p z) (equation q z) =
          IsLocalRing.maximalIdeal (X.presheaf.stalk (point z))) :
    schemeResidueFinitePrimeKernel X point equation selfFinite p q =
      ∑ z : Z,
        if intersectionIdeal (X.presheaf.stalk (point z))
            (equation p z) (equation q z) = ⊤
        then 0
        else Real.log (surfacePointResidueCard X (point z) : ℝ) := by
  unfold schemeResidueFinitePrimeKernel
  rw [if_neg hpq]
  apply Finset.sum_congr rfl
  intro z _
  rcases hLocal z with hd | ht
  · rw [if_pos hd, schemeCartierMultiplicity_eq_zero_of_disjoint
      X point equation p q z hd]
    simp
  · have hn :
        intersectionIdeal (X.presheaf.stalk (point z))
          (equation p z) (equation q z) ≠ ⊤ := by
      rw [ht]
      exact (IsLocalRing.maximalIdeal.isMaximal
        (X.presheaf.stalk (point z))).ne_top
    rw [if_neg hn, schemeCartierMultiplicity_eq_one_of_transverse
      X point equation p q z ht]
    simp

end ArithCoh.Faltings.Calculus
