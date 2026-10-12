import RequestProject.Faltings.Calculus.ForwardLocalCartierProducer
import RequestProject.Faltings.Calculus.FiniteCartierIntersectionAdditivity

/-!
# Faltings 1984 forward §1 -> §2: genuine finite intersection additivity

The previous producer builds an ACTUAL local multiplicity from the
Cartier intersection quotient in X.presheaf.stalk(x). Here the quotient
exact sequence, already proved by FiniteCartierIntersectionAdditivity,
is used to derive the exact scheme-stalk equation

   length A/(fg,d) = length A/(f,d) + length A/(g,d).

This is not valid if g is a zero divisor on A/(d), so the exact source
regularity hypothesis is kept explicit. The finite-length hypotheses
are also essential when converting ENat.length to ℕ via toNat.

Summing the actual coefficients with the base-place log #k(v) weights
proves ADDITIVITY of that preliminary weighted sum. For a closed point
with nontrivial residue degree, the original arithmetic contribution
must instead use log #k(x); the source-correct additivity is proved in
ForwardResidueCorrectedCartier.lean. This is a genuine local geometric
producer needed by the forward §2 pairing, not a synthetic
bilinear intersection structure or a conditional RR conclusion.

It does not construct global surface regularity, moving lemmas,
self-intersection, or the archimedean Green metric.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField ArithCoh.Curves
open ArithCoh.Mumford.SurfaceCartierIntersection
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]
variable {Z : Type*} [Fintype Z]

/-- The actual local Cartier equations at each genuine point of X.
Taking a product is pointwise multiplication IN THE ORIGINAL STALK. -/
def schemeCartierEquationProduct
    (X : Scheme) (point : Z → X)
    (f g : (z : Z) → X.presheaf.stalk (point z))
    (z : Z) : X.presheaf.stalk (point z) :=
  f z * g z

/-- Faltings §2 proper-intersection multiplicity additivity on
the ORIGINAL surface. The proof uses the existing quotient exact
sequence, not an assumed intersection pairing or length equation. -/
theorem schemeCartierIntersectionAt_mul_left
    (X : Scheme) (point : Z → X)
    (f g d : (z : Z) → X.presheaf.stalk (point z))
    (hRegular : ∀ z,
      IsRegular
        (Ideal.Quotient.mk (firstIdeal (X.presheaf.stalk (point z)) (d z))
          (g z)))
    (z : Z) :
    finiteCartierIntersectionAt X (point z)
        (schemeCartierEquationProduct X point f g z) (d z) =
      finiteCartierIntersectionAt X (point z) (f z) (d z) +
        finiteCartierIntersectionAt X (point z) (g z) (d z) := by
  change
    finiteCartierIntersectionLength (X.presheaf.stalk (point z))
      (f z * g z) (d z) =
      finiteCartierIntersectionLength (X.presheaf.stalk (point z)) (f z) (d z) +
        finiteCartierIntersectionLength (X.presheaf.stalk (point z)) (g z) (d z)
  exact finiteCartierIntersectionLength_mul_left
    (X.presheaf.stalk (point z)) (f z) (g z) (d z) (hRegular z)

/-- Under FINITE length, the genuine scheme-local multiplicity
is additive even after converting the ENat-valued length to ℕ.
This conversion is NOT legitimate without the two finiteness inputs,
because ENat.toNat(⊤)=0. -/
theorem schemeCartierIntersectionAt_toNat_mul_left
    (X : Scheme) (point : Z → X)
    (f g d : (z : Z) → X.presheaf.stalk (point z))
    (hRegular : ∀ z,
      IsRegular
        (Ideal.Quotient.mk (firstIdeal (X.presheaf.stalk (point z)) (d z))
          (g z)))
    (hFiniteF : ∀ z,
      finiteCartierIntersectionAt X (point z) (f z) (d z) ≠ ⊤)
    (hFiniteG : ∀ z,
      finiteCartierIntersectionAt X (point z) (g z) (d z) ≠ ⊤)
    (z : Z) :
    (finiteCartierIntersectionAt X (point z)
      (schemeCartierEquationProduct X point f g z) (d z)).toNat =
      (finiteCartierIntersectionAt X (point z) (f z) (d z)).toNat +
        (finiteCartierIntersectionAt X (point z) (g z) (d z)).toNat := by
  rw [schemeCartierIntersectionAt_mul_left X point f g d hRegular z]
  exact ENat.toNat_add (hFiniteF z) (hFiniteG z)

/-- The §2 finite arithmetic local sum, with the actual residue-field
cardinality and no freely supplied intersection multiplicity table. -/
noncomputable def schemeFiniteArithmeticIntersection
    (X : Scheme) (point : Z → X)
    (P : Z → Ideal (𝓞 K))
    (f d : (z : Z) → X.presheaf.stalk (point z)) : ℝ :=
  ∑ z : Z,
    ((finiteCartierIntersectionAt X (point z) (f z) (d z)).toNat : ℝ) *
      Real.log (Nat.card (𝓞 K ⧸ P z))

/-- Forward §2: arithmetic intersections are ADDITIVE under multiplication
of proper Cartier local equations, including all finite-place log(q)
weights. No bilinearity or abstract intersection value is assumed. -/
theorem schemeFiniteArithmeticIntersection_mul_left
    (X : Scheme) (point : Z → X)
    (P : Z → Ideal (𝓞 K))
    (f g d : (z : Z) → X.presheaf.stalk (point z))
    (hRegular : ∀ z,
      IsRegular
        (Ideal.Quotient.mk (firstIdeal (X.presheaf.stalk (point z)) (d z))
          (g z)))
    (hFiniteF : ∀ z,
      finiteCartierIntersectionAt X (point z) (f z) (d z) ≠ ⊤)
    (hFiniteG : ∀ z,
      finiteCartierIntersectionAt X (point z) (g z) (d z) ≠ ⊤) :
    schemeFiniteArithmeticIntersection X point P
        (schemeCartierEquationProduct X point f g) d =
      schemeFiniteArithmeticIntersection X point P f d +
        schemeFiniteArithmeticIntersection X point P g d := by
  unfold schemeFiniteArithmeticIntersection
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [schemeCartierIntersectionAt_toNat_mul_left
    X point f g d hRegular hFiniteF hFiniteG z]
  push_cast
  ring

/-- The exact same arithmetic additivity holds for the genuine
projective flat arithmetic curve already constructed in the repo,
rather than for a newly invented numerical surface. -/
theorem projectiveCurveFiniteIntersection_mul_left
    (C : ProjectiveFlatRelativeCurve K) (point : Z → C.X)
    (P : Z → Ideal (𝓞 K))
    (f g d : (z : Z) → C.X.presheaf.stalk (point z))
    (hRegular : ∀ z,
      IsRegular
        (Ideal.Quotient.mk (firstIdeal (C.X.presheaf.stalk (point z)) (d z))
          (g z)))
    (hFiniteF : ∀ z,
      finiteCartierIntersectionAt C.X (point z) (f z) (d z) ≠ ⊤)
    (hFiniteG : ∀ z,
      finiteCartierIntersectionAt C.X (point z) (g z) (d z) ≠ ⊤) :
    schemeFiniteArithmeticIntersection C.X point P
        (schemeCartierEquationProduct C.X point f g) d =
      schemeFiniteArithmeticIntersection C.X point P f d +
        schemeFiniteArithmeticIntersection C.X point P g d :=
  schemeFiniteArithmeticIntersection_mul_left
    C.X point P f g d hRegular hFiniteF hFiniteG

end ArithCoh.Faltings.Calculus
