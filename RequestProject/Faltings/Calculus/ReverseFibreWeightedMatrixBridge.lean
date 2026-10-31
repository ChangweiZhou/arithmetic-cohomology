import RequestProject.Faltings.Calculus.ArakelovInfiniteFibreExtension
import RequestProject.Faltings.Calculus.ReverseDivisorClassExpansion
import RequestProject.Faltings.Calculus.WeightedFibreHodge

/-!
# Faltings 1984, p.422: build the complete class-expansion inequality

This connects three formerly separate pieces of the existing branch:
(1) the actual real/complex-weighted INFINITE-FIBRE extension formula;
(2) the existing nonpositive weighted finite-fibre matrix theorem
    (`fibreIntersection_nonpos`, from Theorem 4(a));
(3) the corrected divisor decomposition/p.422 expansion.

The source's three fibre equalities and vertical sign are OUTPUTS,
not unproved fields of a synthetic "ZetaSetup" structure.

The remaining geometric prerequisites are explicit: the finite
Arakelov pairing (including finite Green contributions), generic
degree, original divisor presentation, principal orthogonality,
and identifying the true vertical correction intersection with the
numerical intersection matrix. Nothing here claims those are already
constructed on the actual arithmetic surface.

The theorem outputs the exact one-sided p.422 expression; the
negative vertical correction need NOT vanish. This respects the
sign verified directly from the original paper's printed p.422.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

open ArithCoh.Faltings ArithCoh.Faltings.Arithmetic

variable {K : Type*} [Field K] [NumberField K]
variable {Prime ι V : Type*} [Fintype ι] [Fintype V]

/-- The precise backward-gluing statement. Actual infinite-place
multiplicities give both fibre intersection coefficients, and the
previous weighted-matrix theorem supplies the vertical sign. -/
theorem p422_expansion_from_infinite_fibres_and_weighted_matrix
    (finiteI : AdditiveIntersection (FiniteWeilFormal Prime))
    (degree : FiniteWeilFormal Prime →+ ℝ)
    (D₀ E vertical principal omega :
      FormalArakelovDivisor Prime (NumberField.InfinitePlace K))
    (S : ι → FormalArakelovDivisor Prime (NumberField.InfinitePlace K))
    (r : NumberField.InfinitePlace K → ℝ)
    (M : V → V → ℝ) (a u : V → ℝ)
    (g lambda : ℝ)
    (hSectionPresentation :
      (∑ i : ι, S i) =
        D₀ + E +
          includeInfinite Prime (NumberField.InfinitePlace K) r +
          vertical + principal)
    (hPrincipal : ∀ X,
      (arakelovInfinityExtension finiteI degree).pair principal X = 0)
    (hDegreeBase : degree (D₀ + E).1 = (Fintype.card ι : ℝ))
    (hDegreeOmega : degree omega.1 = 2 * g - 2)
    (hMass : archFibreMass r = lambda)
    (hVerticalBase :
      (arakelovInfinityExtension finiteI degree).pair
        vertical (D₀ + E) = 0)
    (hVerticalFibre :
      (arakelovInfinityExtension finiteI degree).pair vertical
        (includeInfinite Prime (NumberField.InfinitePlace K) r) = 0)
    (hVerticalOmega :
      (arakelovInfinityExtension finiteI degree).pair vertical omega = 0)
    (hActualMatrix :
      (arakelovInfinityExtension finiteI degree).pair vertical vertical =
        componentIntersection M u u)
    (ha : ∀ v, 0 < a v)
    (hSym : ∀ i j, M i j = M j i)
    (hFibre : ∀ i, (∑ j : V, M i j * a j) = 0)
    (hOff : ∀ i j, i ≠ j → 0 ≤ M i j) :
    (arakelovInfinityExtension finiteI degree).pair
      (∑ i : ι, S i) (∑ i : ι, S i) +
        (Fintype.card ι : ℝ) *
          (arakelovInfinityExtension finiteI degree).pair
            (∑ i : ι, S i) omega ≤
      (arakelovInfinityExtension finiteI degree).pair
        (D₀ + E) (D₀ + E) +
        2 * g * (Fintype.card ι : ℝ) * lambda +
        (Fintype.card ι : ℝ) *
          (arakelovInfinityExtension finiteI degree).pair
            omega (D₀ + E) := by
  let I := arakelovInfinityExtension (K := K) finiteI degree
  have hVNonpos : I.pair vertical vertical ≤ 0 := by
    change (arakelovInfinityExtension finiteI degree).pair
      vertical vertical ≤ 0
    rw [hActualMatrix]
    exact fibreIntersection_nonpos M a u ha hSym hFibre hOff
  have hFibreSq :
      I.pair
        (includeInfinite Prime (NumberField.InfinitePlace K) r)
        (includeInfinite Prime (NumberField.InfinitePlace K) r) = 0 :=
    arakelovInfinityExtension_fibre_fibre (K := K) finiteI degree r r
  have hBaseFibre :
      I.pair (D₀ + E)
        (includeInfinite Prime (NumberField.InfinitePlace K) r) =
        (Fintype.card ι : ℝ) * lambda :=
    arakelovInfinityExtension_base_fibre finiteI degree
      (D₀ + E) r _ _ hDegreeBase hMass
  have hOmegaFibre :
      I.pair omega
        (includeInfinite Prime (NumberField.InfinitePlace K) r) =
        (2 * g - 2) * lambda :=
    arakelovInfinityExtension_canonical_fibre finiteI degree
      omega r g lambda hDegreeOmega hMass
  exact divisor_class_expansion_le_of_actual_components
    I D₀ E (includeInfinite Prime (NumberField.InfinitePlace K) r)
    vertical principal omega S g lambda
    hSectionPresentation hPrincipal hFibreSq hBaseFibre
    hOmegaFibre hVerticalBase hVerticalFibre hVerticalOmega hVNonpos

end ArithCoh.Faltings.Calculus

/-! ## Port note (Z lane, M21a follow-up, 2026-10-31)

This file had never been built. Minimal compile fix:
`p422_expansion_from_infinite_fibres_and_weighted_matrix`: the untyped
`let I := arakelovInfinityExtension finiteI degree` left the implicit field `K` undetermined
("typeclass instance problem is stuck: NumberField ?m"). Changed to
`arakelovInfinityExtension (K := K) finiteI degree`; the same `(K := K)` was added to the
`arakelovInfinityExtension_fibre_fibre` call in `hFibreSq`. Proof-only; no statement changed.
-/
