import RequestProject.Faltings.Calculus.FormalArakelovDivisor
import RequestProject.Faltings.RRVariation
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw

/-!
# Faltings 1984 §2, pp.389–391: literal infinite-fibre intersection terms

An Arakelov divisor is (D_f, D_∞), with D_f integral and D_∞ real.
The finite-divisor intersection form must already include the actual
complex Green distances; this file does NOT attempt to manufacture it.

Given that finite-divisor pairing and the actual generic degree,
the extension to infinity is FORCED by Faltings's fibre rule:

  (D,E) = (D_f,E_f)
        + deg(D_f) Σ_(v|∞) ε_v E_∞(v)
        + deg(E_f) Σ_(v|∞) ε_v D_∞(v).

Here ε_v = InfinitePlace.mult (1 for real, 2 for complex).
This file builds this extension as an AdditiveIntersection and PROVES
its symmetry, additivity, pairings with all infinite fibres, and
infinite-fibre self-orthogonality. The latter are not assumed fields.

This is source-faithful formal divisor bookkeeping with actual K-places;
it is NOT the original arithmetic surface's global intersection until
the finite pairing, degree, and the geometric divisor correspondence
are constructed and attached independently.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

open ArithCoh.Faltings

variable {K : Type*} [Field K] [NumberField K]
variable {Prime : Type*}

/-- The literal real/complex-multiplicity weighted mass of the
infinite formal fibre coefficients of an Arakelov divisor. -/
noncomputable def archFibreMass
    (r : NumberField.InfinitePlace K → ℝ) : ℝ :=
  ∑ v : NumberField.InfinitePlace K, (v.mult : ℝ) * r v

theorem archFibreMass_add
    (r s : NumberField.InfinitePlace K → ℝ) :
    archFibreMass (r + s) = archFibreMass r + archFibreMass s := by
  unfold archFibreMass
  simp_rw [Pi.add_apply, mul_add]
  exact Finset.sum_add_distrib

@[simp] theorem archFibreMass_zero :
    archFibreMass (K := K) (0 : NumberField.InfinitePlace K → ℝ) = 0 := by
  simp [archFibreMass]

/-- The unique explicit extension formula for a supplied finite
Arakelov intersection restriction and actual generic degree. -/
noncomputable def arakelovInfinityPair
    (finiteI : AdditiveIntersection (FiniteWeilFormal Prime))
    (degree : FiniteWeilFormal Prime →+ ℝ)
    (D E : FormalArakelovDivisor Prime (NumberField.InfinitePlace K)) : ℝ :=
  finiteI.pair D.1 E.1 +
    degree D.1 * archFibreMass E.2 +
    degree E.1 * archFibreMass D.2

theorem arakelovInfinityPair_add_right
    (finiteI : AdditiveIntersection (FiniteWeilFormal Prime))
    (degree : FiniteWeilFormal Prime →+ ℝ)
    (D E F : FormalArakelovDivisor Prime (NumberField.InfinitePlace K)) :
    arakelovInfinityPair finiteI degree D (E + F) =
      arakelovInfinityPair finiteI degree D E +
        arakelovInfinityPair finiteI degree D F := by
  cases D with
  | mk d dr =>
    cases E with
    | mk e er =>
      cases F with
      | mk f fr =>
        change
          finiteI.pair d (e + f) +
            degree d * archFibreMass (er + fr) +
            degree (e + f) * archFibreMass dr =
          (finiteI.pair d e + degree d * archFibreMass er +
             degree e * archFibreMass dr) +
          (finiteI.pair d f + degree d * archFibreMass fr +
             degree f * archFibreMass dr)
        rw [finiteI.add_right, map_add, archFibreMass_add]
        ring

theorem arakelovInfinityPair_symm
    (finiteI : AdditiveIntersection (FiniteWeilFormal Prime))
    (degree : FiniteWeilFormal Prime →+ ℝ)
    (D E : FormalArakelovDivisor Prime (NumberField.InfinitePlace K)) :
    arakelovInfinityPair finiteI degree D E =
      arakelovInfinityPair finiteI degree E D := by
  unfold arakelovInfinityPair
  rw [finiteI.symm D.1 E.1]
  ring

/-- An actually defined symmetric additive pairing on the source's
formal finite/infinite divisor group, dependent only on the still-open
finite-divisor geometric pairing and generic degree producers. -/
noncomputable def arakelovInfinityExtension
    (finiteI : AdditiveIntersection (FiniteWeilFormal Prime))
    (degree : FiniteWeilFormal Prime →+ ℝ) :
    AdditiveIntersection
      (FormalArakelovDivisor Prime (NumberField.InfinitePlace K)) where
  pair := arakelovInfinityPair finiteI degree
  add_right := arakelovInfinityPair_add_right finiteI degree
  symm := arakelovInfinityPair_symm finiteI degree

/-- Faltings's exact §2 finite-versus-infinite fibre rule is a THEOREM
of the constructed extension, with true number-field place weights. -/
theorem arakelovInfinityExtension_pair_fibre
    (finiteI : AdditiveIntersection (FiniteWeilFormal Prime))
    (degree : FiniteWeilFormal Prime →+ ℝ)
    (D : FormalArakelovDivisor Prime (NumberField.InfinitePlace K))
    (r : NumberField.InfinitePlace K → ℝ) :
    (arakelovInfinityExtension finiteI degree).pair D
      (includeInfinite Prime (NumberField.InfinitePlace K) r) =
      degree D.1 * archFibreMass r := by
  change finiteI.pair D.1 0 + degree D.1 * archFibreMass r +
      degree 0 * archFibreMass D.2 = degree D.1 * archFibreMass r
  simp [finiteI.zero_right]

/-- Any two infinite formal fibre divisors are orthogonal, hence any
infinite-fibre combination has square zero. -/
theorem arakelovInfinityExtension_fibre_fibre
    (finiteI : AdditiveIntersection (FiniteWeilFormal Prime))
    (degree : FiniteWeilFormal Prime →+ ℝ)
    (r s : NumberField.InfinitePlace K → ℝ) :
    (arakelovInfinityExtension finiteI degree).pair
      (includeInfinite Prime (NumberField.InfinitePlace K) r)
      (includeInfinite Prime (NumberField.InfinitePlace K) s) = 0 := by
  rw [arakelovInfinityExtension_pair_fibre]
  simp [includeInfinite]

/-- The horizontal-fibre coefficient d * lambda is obtained from
the ACTUAL formal degree d and archimedean mass lambda. -/
theorem arakelovInfinityExtension_base_fibre
    (finiteI : AdditiveIntersection (FiniteWeilFormal Prime))
    (degree : FiniteWeilFormal Prime →+ ℝ)
    (D : FormalArakelovDivisor Prime (NumberField.InfinitePlace K))
    (r : NumberField.InfinitePlace K → ℝ) (d lambda : ℝ)
    (hDegree : degree D.1 = d)
    (hMass : archFibreMass r = lambda) :
    (arakelovInfinityExtension finiteI degree).pair D
      (includeInfinite Prime (NumberField.InfinitePlace K) r) =
        d * lambda := by
  rw [arakelovInfinityExtension_pair_fibre, hDegree, hMass]

/-- Likewise (ω,F) = (2g-2) lambda, with the dualizing degree as
its one genuinely geometric input. -/
theorem arakelovInfinityExtension_canonical_fibre
    (finiteI : AdditiveIntersection (FiniteWeilFormal Prime))
    (degree : FiniteWeilFormal Prime →+ ℝ)
    (omega : FormalArakelovDivisor Prime (NumberField.InfinitePlace K))
    (r : NumberField.InfinitePlace K → ℝ) (g lambda : ℝ)
    (hDegree : degree omega.1 = 2 * g - 2)
    (hMass : archFibreMass r = lambda) :
    (arakelovInfinityExtension finiteI degree).pair omega
      (includeInfinite Prime (NumberField.InfinitePlace K) r) =
        (2 * g - 2) * lambda := by
  rw [arakelovInfinityExtension_pair_fibre, hDegree, hMass]

end ArithCoh.Faltings.Calculus

