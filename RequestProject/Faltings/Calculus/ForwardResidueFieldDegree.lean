import RequestProject.Faltings.Calculus.ForwardResidueBaseComparison
import Mathlib.FieldTheory.Finiteness
import Mathlib.RingTheory.LocalRing.ResidueField.Defs

/-!
# Faltings 1984 §2: derive the finite-residue-degree cardinality formula

Previous §2 code correctly identified that a closed intersection point x
can have residue extension κ(x)/κ(v), where v=f(x) in Spec(O_K).
The previous local comparison required the NUMERIC hypothesis

    #κ(x) = (#κ(v)) ^ residueDegree(x).

Here that identity is DERIVED from the actual finite-dimensional
residue-field extension: a finite vector space over a finite field
has cardinality (size of base field) ^ dimension.

We work with the ACTUAL two quotient rings:
  κ(v) = O_K / P_v,
  κ(x) = O_{X,x} / maximalIdeal(O_{X,x}).

The remaining geometric inputs are precisely the residue-field
Algebra structure induced by the original morphism and module
finiteness of the extension. We do NOT postulate the numeric formula
or the final arithmetic intersection identity.

This is distinct from the generic horizontal closed-point degree
tower theorem and retains the correct finite *vertical* residue norms.
No assumption of arithmetic RR, Hodge, Noether, global pairing, or
Quillen comparison is made.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField ArithCoh.Curves

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]
variable {Z : Type*}

/-- The actual finite field-extension degree at a chosen surface point,
defined using the original quotient local rings rather than an
arbitrary natural-valued residue-degree function. -/
noncomputable def originalSurfaceResidueFinrank
    (C : ProjectiveFlatRelativeCurve K)
    (point : Z → C.X)
    (P : Z → Ideal (𝓞 K))
    [∀ z, (P z).IsMaximal]
    [∀ z, Algebra (𝓞 K ⧸ P z)
      (C.X.presheaf.stalk (point z) ⧸
        IsLocalRing.maximalIdeal (C.X.presheaf.stalk (point z)))]
    [∀ z, Module.Finite (𝓞 K ⧸ P z)
      (C.X.presheaf.stalk (point z) ⧸
        IsLocalRing.maximalIdeal (C.X.presheaf.stalk (point z)))]
    (z : Z) : ℕ := by
  letI : Field (𝓞 K ⧸ P z) := Ideal.Quotient.field (P z)
  exact Module.finrank (𝓞 K ⧸ P z)
    (C.X.presheaf.stalk (point z) ⧸
      IsLocalRing.maximalIdeal (C.X.presheaf.stalk (point z)))

/-- The residue cardinality identity is a genuine CONSEQUENCE of the
finite-dimensional vector-space structure over the original base
residue field, not an abstract `hCard` hypothesis. -/
theorem originalSurfaceResidueCard_eq_pow_finrank
    (C : ProjectiveFlatRelativeCurve K)
    (point : Z → C.X)
    (P : Z → Ideal (𝓞 K))
    [∀ z, (P z).IsMaximal]
    [∀ z, Algebra (𝓞 K ⧸ P z)
      (C.X.presheaf.stalk (point z) ⧸
        IsLocalRing.maximalIdeal (C.X.presheaf.stalk (point z)))]
    [∀ z, Module.Finite (𝓞 K ⧸ P z)
      (C.X.presheaf.stalk (point z) ⧸
        IsLocalRing.maximalIdeal (C.X.presheaf.stalk (point z)))]
    (z : Z) :
    surfacePointResidueCard C.X (point z) =
      Nat.card (𝓞 K ⧸ P z) ^
        originalSurfaceResidueFinrank C point P z := by
  letI : Field (𝓞 K ⧸ P z) := Ideal.Quotient.field (P z)
  change Nat.card (C.X.presheaf.stalk (point z) ⧸
        IsLocalRing.maximalIdeal (C.X.presheaf.stalk (point z))) =
      Nat.card (𝓞 K ⧸ P z) ^
        Module.finrank (𝓞 K ⧸ P z)
          (C.X.presheaf.stalk (point z) ⧸
            IsLocalRing.maximalIdeal (C.X.presheaf.stalk (point z)))
  exact Module.natCard_eq_pow_finrank

/-- The previously conditional base-place normalization of the
ACTUAL surface-residue-weighted Cartier intersection no longer
requires a supplied cardinality equation. Its only remaining
residue-theoretic hypotheses are the algebra map and module
finiteness of the genuine residue-field extension. -/
theorem originalSurfaceResidueIntersection_eq_base_finrank
    [Fintype Z]
    (C : ProjectiveFlatRelativeCurve K)
    (point : Z → C.X)
    [∀ z, (originalSurfaceBaseIdeal C point z).IsMaximal]
    [∀ z, Algebra (𝓞 K ⧸ originalSurfaceBaseIdeal C point z)
      (C.X.presheaf.stalk (point z) ⧸
        IsLocalRing.maximalIdeal (C.X.presheaf.stalk (point z)))]
    [∀ z, Module.Finite
      (𝓞 K ⧸ originalSurfaceBaseIdeal C point z)
      (C.X.presheaf.stalk (point z) ⧸
        IsLocalRing.maximalIdeal (C.X.presheaf.stalk (point z)))]
    (f g : (z : Z) → C.X.presheaf.stalk (point z)) :
    schemeFiniteResidueIntersection C.X point f g =
      ∑ z : Z,
        ((finiteCartierIntersectionAt C.X (point z)
            (f z) (g z)).toNat : ℝ) *
          ((originalSurfaceResidueFinrank C point
              (originalSurfaceBaseIdeal C point) z : ℝ) *
            Real.log (Nat.card
              (𝓞 K ⧸ originalSurfaceBaseIdeal C point z) : ℝ)) := by
  apply originalSurfaceResidueIntersection_eq_base_degree
    C point
    (originalSurfaceResidueFinrank C point (originalSurfaceBaseIdeal C point))
  intro z
  exact originalSurfaceResidueCard_eq_pow_finrank
    C point (originalSurfaceBaseIdeal C point) z

end ArithCoh.Faltings.Calculus
