import RequestProject.Faltings.Calculus.ForwardResidueCorrectedCartier
import Mathlib.RingTheory.Ideal.IsPrincipal

/-!
# Faltings 1984 §1→§2: Cartier IDEALS determine local intersection

The preceding forward proof accepts local Cartier EQUATIONS at every
scheme-stalk point, whereas the intrinsic geometric datum of a Cartier
divisor is its locally principal invertible IDEAL SHEAF.

This file makes the first concrete conversion on the ORIGINAL arithmetic
scheme. For a finite set of divisor labels and closed intersection points:

* input the actual STALK IDEALS I_p(x), not freely selected equations;
* if those ideals are principal, construct local equations with the
  existing Mathlib IsPrincipal.generator;
* show (f_p,f_q) = I_p(x) + I_q(x), an equality of ACTUAL ideals;
* derive equality of actual quotient MODULE LENGTHS and the
  residue-weighted arithmetic pairing for ANY TWO local generators
  of those same intrinsic ideals.

The generator-independence result does NOT assume units, regularity,
an Arakelov intersection pairing, or Riemann--Roch. An optional theorem
additionally recovers the usual Cartier unit transition from the
ideal equality whenever the original local ring is a domain.

Geometric remaining gate: produce the stalk ideals of the ORIGINAL
codimension-one Weil divisors and prove they are locally principal,
then prove finite support/properness. These do not follow from a
mere projective-flat input. Diagonal self-intersection continues to
use the independent adjunction / Green regular part, not A/(f,f).

Typechecked with the pinned Lean 4.28.0/Mathlib toolchain on 2026-10-14
(qualified `intersectionIdeal`, `simp` for the diagonal case).
-/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry NumberField
open ArithCoh.Curves
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]
variable {Prime Z : Type*} [Fintype Prime] [DecidableEq Prime] [Fintype Z]

/-- An original divisor's actual locally principal ideal in the
original surface stalk is an intrinsic input, before any equation. -/
abbrev schemeCartierStalkIdeals (X : Scheme) (point : Z → X) :=
  Prime → (z : Z) → Ideal (X.presheaf.stalk (point z))

/-- Pick the LOCAL equation from an actual principal ideal, rather
than assuming an equation table. -/
noncomputable def schemeCartierEquationOfIdeal
    (X : Scheme) (point : Z → X)
    (ideals : schemeCartierStalkIdeals (Prime := Prime) X point)
    (hPrincipal : ∀ p z, (ideals p z).IsPrincipal)
    (p : Prime) (z : Z) : X.presheaf.stalk (point z) := by
  letI : (ideals p z).IsPrincipal := hPrincipal p z
  exact Submodule.IsPrincipal.generator (ideals p z)

/-- The chosen actual equation generates EXACTLY the input divisor
ideal, by Mathlib's principal-generator theorem. -/
theorem schemeCartierEquationOfIdeal_span
    (X : Scheme) (point : Z → X)
    (ideals : schemeCartierStalkIdeals (Prime := Prime) X point)
    (hPrincipal : ∀ p z, (ideals p z).IsPrincipal)
    (p : Prime) (z : Z) :
    Ideal.span {schemeCartierEquationOfIdeal X point ideals hPrincipal p z} =
      ideals p z := by
  letI : (ideals p z).IsPrincipal := hPrincipal p z
  exact Submodule.IsPrincipal.span_singleton_generator (ideals p z)

/-- LOCAL PAIR IDEAL of the equations equals the sum of the intrinsic
Cartier divisor ideals; no equality of intersections is a premise. -/
theorem schemeCartierPairIdeal_eq_sup
    (X : Scheme) (point : Z → X)
    (ideals : schemeCartierStalkIdeals (Prime := Prime) X point)
    (equation : Prime → (z : Z) → X.presheaf.stalk (point z))
    (hEquation : ∀ p z, Ideal.span {equation p z} = ideals p z)
    (p q : Prime) (z : Z) :
    ArithCoh.Mumford.SurfaceCartierIntersection.intersectionIdeal (X.presheaf.stalk (point z))
        (equation p z) (equation q z) =
      ideals p z ⊔ ideals q z := by
  change Ideal.span {equation p z, equation q z} =
    ideals p z ⊔ ideals q z
  rw [Ideal.span_insert, hEquation p z, hEquation q z]

/-- Source-level finite Cartier intersection, now defined INTRINSICALLY
from the pair of ideal subsheaf stalks, not arbitrary frames. -/
noncomputable def schemeCartierIdealIntersectionLength
    (X : Scheme) (point : Z → X)
    (ideals : schemeCartierStalkIdeals (Prime := Prime) X point)
    (p q : Prime) (z : Z) : ℕ∞ :=
  Module.length (X.presheaf.stalk (point z))
    ((X.presheaf.stalk (point z)) ⧸ (ideals p z ⊔ ideals q z))

/-- Actual intersection QUOTIENT length of equations agrees with
the intrinsic Cartier-ideal length. -/
theorem schemeCartierIdealIntersectionLength_eq
    (X : Scheme) (point : Z → X)
    (ideals : schemeCartierStalkIdeals (Prime := Prime) X point)
    (equation : Prime → (z : Z) → X.presheaf.stalk (point z))
    (hEquation : ∀ p z, Ideal.span {equation p z} = ideals p z)
    (p q : Prime) (z : Z) :
    finiteCartierIntersectionAt X (point z)
        (equation p z) (equation q z) =
      schemeCartierIdealIntersectionLength X point ideals p q z := by
  change
    Module.length (X.presheaf.stalk (point z))
      ((X.presheaf.stalk (point z)) ⧸
        ArithCoh.Mumford.SurfaceCartierIntersection.intersectionIdeal (X.presheaf.stalk (point z))
          (equation p z) (equation q z)) =
    Module.length (X.presheaf.stalk (point z))
      ((X.presheaf.stalk (point z)) ⧸ (ideals p z ⊔ ideals q z))
  rw [schemeCartierPairIdeal_eq_sup X point ideals equation hEquation p q z]

/-- The constructed PRINCIPAL generators give the same intrinsic
local module length, not just an abstract numeric pairing. -/
theorem schemeCartierEquationOfIdeal_length
    (X : Scheme) (point : Z → X)
    (ideals : schemeCartierStalkIdeals (Prime := Prime) X point)
    (hPrincipal : ∀ p z, (ideals p z).IsPrincipal)
    (p q : Prime) (z : Z) :
    finiteCartierIntersectionAt X (point z)
        (schemeCartierEquationOfIdeal X point ideals hPrincipal p z)
        (schemeCartierEquationOfIdeal X point ideals hPrincipal q z) =
      schemeCartierIdealIntersectionLength X point ideals p q z := by
  exact schemeCartierIdealIntersectionLength_eq
    X point ideals
    (schemeCartierEquationOfIdeal X point ideals hPrincipal)
    (schemeCartierEquationOfIdeal_span X point ideals hPrincipal)
    p q z

/-- ANY TWO sets of generators of the SAME Cartier ideals yield
identical local natural-number multiplicities. There is no need to
assume a unit equality or final intersection invariance. -/
theorem schemeCartierMultiplicity_eq_of_same_ideals
    (X : Scheme) (point : Z → X)
    (ideals : schemeCartierStalkIdeals (Prime := Prime) X point)
    (equation₁ equation₂ :
      Prime → (z : Z) → X.presheaf.stalk (point z))
    (hEquation₁ : ∀ p z, Ideal.span {equation₁ p z} = ideals p z)
    (hEquation₂ : ∀ p z, Ideal.span {equation₂ p z} = ideals p z)
    (p q : Prime) (z : Z) :
    schemeCartierMultiplicity X point equation₁ p q z =
      schemeCartierMultiplicity X point equation₂ p q z := by
  unfold schemeCartierMultiplicity
  rw [schemeCartierIdealIntersectionLength_eq
      X point ideals equation₁ hEquation₁ p q z,
    schemeCartierIdealIntersectionLength_eq
      X point ideals equation₂ hEquation₂ p q z]

/-- The CORRECT arithmetic finite-pair kernel is INTRINSIC in the
Cartier ideals. Its independence from equation frames follows from
the just-proved actual quotient length identity. -/
theorem schemeResidueFiniteKernel_eq_of_same_ideals
    (X : Scheme) (point : Z → X)
    (ideals : schemeCartierStalkIdeals (Prime := Prime) X point)
    (equation₁ equation₂ :
      Prime → (z : Z) → X.presheaf.stalk (point z))
    (hEquation₁ : ∀ p z, Ideal.span {equation₁ p z} = ideals p z)
    (hEquation₂ : ∀ p z, Ideal.span {equation₂ p z} = ideals p z)
    (selfFinite : Prime → ℝ) (p q : Prime) :
    schemeResidueFinitePrimeKernel X point equation₁ selfFinite p q =
      schemeResidueFinitePrimeKernel X point equation₂ selfFinite p q := by
  unfold schemeResidueFinitePrimeKernel
  by_cases hpq : p = q
  · subst q
    simp
  · simp only [if_neg hpq]
    apply Finset.sum_congr rfl
    intro z _
    rw [schemeCartierMultiplicity_eq_of_same_ideals
      X point ideals equation₁ equation₂ hEquation₁ hEquation₂ p q z]

/-- The ENTIRE finite/Green prime pair kernel is independent of the
choice of principal equations, retaining the independent self/Green
geometric inputs. -/
theorem schemeResidueTotalKernel_eq_of_same_ideals
    (X : Scheme) (point : Z → X)
    (ideals : schemeCartierStalkIdeals (Prime := Prime) X point)
    (equation₁ equation₂ :
      Prime → (z : Z) → X.presheaf.stalk (point z))
    (hEquation₁ : ∀ p z, Ideal.span {equation₁ p z} = ideals p z)
    (hEquation₂ : ∀ p z, Ideal.span {equation₂ p z} = ideals p z)
    (selfFinite : Prime → ℝ)
    (green : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (p q : Prime) :
    schemeResidueTotalKernel X point equation₁ selfFinite green p q =
      schemeResidueTotalKernel X point equation₂ selfFinite green p q := by
  unfold schemeResidueTotalKernel
  rw [schemeResidueFiniteKernel_eq_of_same_ideals
    X point ideals equation₁ equation₂ hEquation₁ hEquation₂ selfFinite p q]

/-- Full §2 formal-Arakelov arithmetic pairing is independent of
EITHER local Cartier generator choice. Its derivation only uses equality
of the ORIGINAL Cartier ideals, not an assumed global isometry. -/
theorem schemeResidueArakelovPairing_eq_of_same_ideals
    (X : Scheme) (point : Z → X)
    (ideals : schemeCartierStalkIdeals (Prime := Prime) X point)
    (equation₁ equation₂ :
      Prime → (z : Z) → X.presheaf.stalk (point z))
    (hEquation₁ : ∀ p z, Ideal.span {equation₁ p z} = ideals p z)
    (hEquation₂ : ∀ p z, Ideal.span {equation₂ p z} = ideals p z)
    (selfFinite : Prime → ℝ)
    (green : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (degree : Prime → ℝ)
    (D E : FormalArakelovDivisor Prime (NumberField.InfinitePlace K)) :
    arakelovPairingReverse
        (schemeResidueTotalKernel X point equation₁ selfFinite green)
        degree D E =
      arakelovPairingReverse
        (schemeResidueTotalKernel X point equation₂ selfFinite green)
        degree D E := by
  have hKernel :
      schemeResidueTotalKernel X point equation₁ selfFinite green =
      schemeResidueTotalKernel X point equation₂ selfFinite green := by
    funext p q
    exact schemeResidueTotalKernel_eq_of_same_ideals
      X point ideals equation₁ equation₂ hEquation₁ hEquation₂
      selfFinite green p q
  rw [hKernel]

/-- On integral-domain stalks, equality of the intrinsic Cartier
ideals implies that two defining equations actually differ by an
invertible UNIT, as required for a Cartier frame transition. -/
theorem schemeCartierGenerators_associated
    (X : Scheme) (point : Z → X)
    [∀ z : Z, IsDomain (X.presheaf.stalk (point z))]
    (ideals : schemeCartierStalkIdeals (Prime := Prime) X point)
    (equation₁ equation₂ :
      Prime → (z : Z) → X.presheaf.stalk (point z))
    (hEquation₁ : ∀ p z, Ideal.span {equation₁ p z} = ideals p z)
    (hEquation₂ : ∀ p z, Ideal.span {equation₂ p z} = ideals p z)
    (p : Prime) (z : Z) :
    ∃ u : (X.presheaf.stalk (point z))ˣ,
      equation₁ p z * (u : X.presheaf.stalk (point z)) = equation₂ p z := by
  have h : Ideal.span {equation₁ p z} =
      Ideal.span {equation₂ p z} :=
    (hEquation₁ p z).trans (hEquation₂ p z).symm
  exact Ideal.span_singleton_eq_span_singleton.mp h

end ArithCoh.Faltings.Calculus
