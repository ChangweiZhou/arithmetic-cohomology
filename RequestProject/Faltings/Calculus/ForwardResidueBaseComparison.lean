import RequestProject.Faltings.Calculus.ForwardResidueCorrectedCartier
import RequestProject.Faltings.Calculus.ForwardOriginalBaseNormalization

/-!
# Faltings 1984 forward: original surface residue-degree/base-norm comparison

The prior forward base-prime kernel is valid as written only when
surface-point residue degree over its base prime is ONE. Otherwise
it misses the factor [κ(x):κ(v)].

This module proves the exact normalization relation between the
correct surface-residue version and the earlier base-prime formulas.
The residue cardinality extension formula itself remains an explicit
earlier geometric/finite-field input, NOT a false claim that every
closed intersection point has rational residue field.

No arithmetic RR, Noether, Hodge, self-intersection or Green metric
identity is assumed. The old `originalSurfacePrimePairKernel`
should NOT be used as the full original arithmetic intersection kernel
at arbitrary nontrivial residue degree.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField ArithCoh.Curves
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]
variable {Prime Z : Type*} [Fintype Prime] [DecidableEq Prime] [Fintype Z]

/-- The source geometric base morphism determines the actual residue
norm. Keeping the residue degree makes the arithmetic local
weight correct for ALL finite field extensions, not just κ(x)=κ(v). -/
theorem originalSurfaceResidueIntersection_eq_base_degree
    (C : ProjectiveFlatRelativeCurve K)
    (point : Z → C.X)
    (residueDegree : Z → ℕ)
    (hCard : ∀ z,
      surfacePointResidueCard C.X (point z) =
        Nat.card (𝓞 K ⧸ originalSurfaceBaseIdeal C point z) ^
          residueDegree z)
    (f d : (z : Z) → C.X.presheaf.stalk (point z)) :
    schemeFiniteResidueIntersection C.X point f d =
      ∑ z : Z,
        ((finiteCartierIntersectionAt C.X (point z) (f z) (d z)).toNat : ℝ) *
          ((residueDegree z : ℝ) *
            Real.log (Nat.card
              (𝓞 K ⧸ originalSurfaceBaseIdeal C point z) : ℝ)) := by
  exact schemeFiniteResidueIntersection_eq_base_norm
    C.X point (originalSurfaceBaseIdeal C point) residueDegree hCard f d

/-- Only on RESIDUE-DEGREE-ONE charts does the earlier finite sum
weighted by log #κ(v) agree with the true arithmetic intersection
weighted by log #κ(x). The missing geometric hypothesis is made
completely explicit. -/
theorem originalSurfaceFiniteIntersection_eq_residue_of_degreeOne
    (C : ProjectiveFlatRelativeCurve K)
    (point : Z → C.X)
    (hDegreeOne : ∀ z,
      surfacePointResidueCard C.X (point z) =
        Nat.card (𝓞 K ⧸ originalSurfaceBaseIdeal C point z))
    (f d : (z : Z) → C.X.presheaf.stalk (point z)) :
    originalSurfaceFiniteIntersection C point f d =
      schemeFiniteResidueIntersection C.X point f d := by
  unfold originalSurfaceFiniteIntersection schemeFiniteArithmeticIntersection
    schemeFiniteResidueIntersection
  apply Finset.sum_congr rfl
  intro z _
  rw [hDegreeOne z]

/-- On residue-degree-one charts, the previously committed base-prime
Cartier/Green finite kernel is literally the corrected residue-field
kernel. The normalizing hypothesis is about actual field cardinalities,
not about the desired global arithmetic pairing. -/
theorem originalSurfacePrimeKernel_eq_residue_of_degreeOne
    (C : ProjectiveFlatRelativeCurve K)
    (point : Z → C.X)
    (hDegreeOne : ∀ z,
      surfacePointResidueCard C.X (point z) =
        Nat.card (𝓞 K ⧸ originalSurfaceBaseIdeal C point z))
    (equation : Prime → (z : Z) → C.X.presheaf.stalk (point z))
    (selfFinite : Prime → ℝ)
    (green : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (p q : Prime) :
    originalSurfacePrimePairKernel C point equation selfFinite green p q =
      schemeResidueTotalKernel C.X point equation selfFinite green p q := by
  unfold originalSurfacePrimePairKernel totalArithmeticKernel
    schemeResidueTotalKernel
  congr 1
  unfold finiteArithmeticKernel schemeResidueFinitePrimeKernel
  by_cases hpq : p = q
  · simp [hpq]
  · simp only [if_neg hpq]
    apply Finset.sum_congr rfl
    intro z _
    rw [hDegreeOne z]

end ArithCoh.Faltings.Calculus
