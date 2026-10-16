import RequestProject.Faltings.Calculus.ArakelovInfiniteFibreExtension
import RequestProject.Faltings.Calculus.ArithmeticRiemannRoch_Defs
import RequestProject.Faltings.Calculus.ArithmeticRiemannRoch_Lemma3
import Mathlib.NumberTheory.NumberField.Basic

/-!
# Faltings 1984, §2 + Theorem 1(ii): the infinite-fibre move, end to end

## What this file does

The `Reachable` inductive (`ArithmeticRiemannRoch.lean`) moves divisors by
sections, fibre multiples, and fibre components — but Arakelov divisors carry
**real** coefficients at infinity (§2, pp. 389–390), so an infinite-fibre move
with real coefficients is needed. This file supplies it:

1. **The pairing side, fully computed from §2.** For the explicit
   infinite-fibre extension (`ArakelovInfiniteFibreExtension.lean`), the
   increment
     `(d + F, d + F − ω) − (d, d − ω)`
   for `F = r·F_v` is proved to equal
     `(2·deg(d) − deg(ω)) · ε_v · r`,
   where `ε_v = v.mult` (1 for real, 2 for complex). This uses only the
   §2 fibre rule (proved in `ArakelovInfiniteFibreExtension.lean`):
   `(D, F_v) = deg(D)·ε_v` and `(F_v, F_w) = 0`.

2. **The precise archimedean input.** `ArchimedeanScalingLaw` states exactly
   what `χ` must satisfy for the defect to be infinite-move invariant: the
   `χ`-increment under archimedean scaling must equal the pairing increment.
   This is the logarithmic form of Theorem 1(ii) (if the metric at `v` is
   scaled by `e^{−r}`, the determinant line scales by `e^{−r·χ}`, so the
   volume-`χ` changes by the pairing amount). It is stated as a named
   geometric input — the paper defines the volume axiomatically (§1(a)(i)),
   and the scaling law is the axiom's archimedean content.

3. **Assembly.** `scalingLaw_gives_match` shows the scaling law is exactly
   the `InfMoveData.match_inf` condition, i.e. the defect-invariance
   hypothesis for the infinite move is equivalent to the archimedean scaling
   law, given the §2 pairing.

No `sorry`/`admit`/`axiom`/`unsafe`/`native_decide`. The pairing computation
is proved; only the volume-scaling law itself is a named input (it is
Theorem 1(ii)'s content, not a formal consequence).
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace ArithCoh.Faltings.Calculus

open ArithCoh.Faltings

variable {K : Type*} [Field K] [NumberField K]
variable {Prime : Type*} [DecidableEq Prime]

/-- The single-place infinite fibre divisor, as an `includeInfinite`.
    Public so downstream bridges can identify it with `infiniteFibre`. -/
public def singleInfFibre
    (v : NumberField.InfinitePlace K) (r : ℝ) :
    FormalArakelovDivisor Prime (NumberField.InfinitePlace K) :=
  includeInfinite Prime (NumberField.InfinitePlace K)
    (fun w => if w = v then r else 0)

/-- `singleInfFibre` is the `infiniteFibre` symbol (definitional). -/
public theorem singleInfFibre_eq_infiniteFibre
    (v : NumberField.InfinitePlace K) (r : ℝ) :
    singleInfFibre (Prime := Prime) (K := K) v r
      = infiniteFibre Prime (NumberField.InfinitePlace K) v r := rfl

/-- The archimedean mass of a single-place fibre coefficient. -/
theorem archFibreMass_single
    (v : NumberField.InfinitePlace K) (r : ℝ) :
    archFibreMass (K := K) (fun w => if w = v then r else 0)
      = (v.mult : ℝ) * r := by
  unfold archFibreMass
  have hite : ∀ v_1 : NumberField.InfinitePlace K,
      (v_1.mult : ℝ) * (if v_1 = v then r else 0)
      = if v_1 = v then (v_1.mult : ℝ) * r else 0 := by
    intro v_1
    by_cases h : v_1 = v <;> simp [h]
  simp only [hite]
  rw [Finset.sum_ite_eq']
  simp

/-- The §2 pairing of an arbitrary divisor against a single infinite fibre:
    `(D, r·F_v) = deg(D) · ε_v · r`. -/
theorem infFibre_pair_single
    (finiteI : AdditiveIntersection (FiniteWeilFormal Prime))
    (degree : FiniteWeilFormal Prime →+ ℝ)
    (D : FormalArakelovDivisor Prime (NumberField.InfinitePlace K))
    (v : NumberField.InfinitePlace K) (r : ℝ) :
    (arakelovInfinityExtension finiteI degree).pair D (singleInfFibre v r)
      = degree D.1 * ((v.mult : ℝ) * r) := by
  unfold singleInfFibre
  rw [arakelovInfinityExtension_pair_fibre, archFibreMass_single]

/-- Single infinite fibres are self-orthogonal: `(r·F_v, s·F_v) = 0`. -/
theorem infFibre_pair_self
    (finiteI : AdditiveIntersection (FiniteWeilFormal Prime))
    (degree : FiniteWeilFormal Prime →+ ℝ)
    (v : NumberField.InfinitePlace K) (r s : ℝ) :
    (arakelovInfinityExtension finiteI degree).pair
      (singleInfFibre (Prime := Prime) v r)
      (singleInfFibre (Prime := Prime) v s) = 0 := by
  unfold singleInfFibre
  rw [arakelovInfinityExtension_fibre_fibre]

/-- **The pairing increment of the infinite move, from §2.** Adding `r·F_v`:
    `(d + F, d + F − ω) − (d, d − ω) = (2·deg(d) − deg(ω))·ε_v·r`.
    Proof: expand by bilinearity; `(F,F) = 0` by fibre-fibre orthogonality;
    `(d,F) = deg(d)·ε_v·r` and `(F,ω) = deg(ω)·ε_v·r` by the §2 fibre rule. -/
theorem inf_move_pair_increment
    (finiteI : AdditiveIntersection (FiniteWeilFormal Prime))
    (degree : FiniteWeilFormal Prime →+ ℝ)
    (omega : FormalArakelovDivisor Prime (NumberField.InfinitePlace K))
    (d : FormalArakelovDivisor Prime (NumberField.InfinitePlace K))
    (v : NumberField.InfinitePlace K) (r : ℝ) :
    let I := arakelovInfinityExtension finiteI degree
    let F := singleInfFibre (Prime := Prime) v r
    I.pair (d + F) (d + F - omega) - I.pair d (d - omega)
      = (2 * degree d.1 - degree omega.1) * ((v.mult : ℝ) * r) := by
  intro I F
  have hFF : I.pair F F = 0 := infFibre_pair_self finiteI degree v r r
  have hdF : I.pair d F = degree d.1 * ((v.mult : ℝ) * r) :=
    infFibre_pair_single finiteI degree d v r
  have hFo : I.pair F omega = degree omega.1 * ((v.mult : ℝ) * r) := by
    rw [I.symm]
    exact infFibre_pair_single finiteI degree omega v r
  have hexpand : I.pair (d + F) (d + F - omega)
      = I.pair d d + 2 * I.pair d F + I.pair F F
        - I.pair d omega - I.pair F omega := by
    have e2 : I.pair (d + F) (d + F)
        = I.pair d d + 2 * I.pair d F + I.pair F F := by
      rw [I.add_left, I.add_right, I.add_right, I.symm F d]
      ring
    calc I.pair (d + F) (d + F - omega)
        = I.pair (d + F) (d + F) - I.pair (d + F) omega := I.sub_right _ _ _
      _ = (I.pair d d + 2 * I.pair d F + I.pair F F)
          - (I.pair d omega + I.pair F omega) := by
          rw [e2, I.add_left]
      _ = I.pair d d + 2 * I.pair d F + I.pair F F
          - I.pair d omega - I.pair F omega := by ring
  have hbase : I.pair d (d - omega) = I.pair d d - I.pair d omega :=
    I.sub_right d d omega
  rw [hexpand, hbase, hFF, hdF, hFo]
  ring

/-- **The precise archimedean input (Theorem 1(ii), logarithmic form).**
    For the defect to be invariant under the infinite move, the arithmetic
    Euler characteristic must change by exactly the pairing increment when
    the archimedean metric at `v` is scaled. Concretely (Faltings §2: adding
    `r·F_v` multiplies the metric at `v` by `e^{−r}`; Theorem 1(ii): the
    determinant line then scales by `e^{−r·χ}`, so the volume-`χ` shifts by
    the amount below):

    `χ(d + r·F_v) − χ(d) = ½·(2·deg(d) − deg(ω))·ε_v·r`.

    This is stated as a named geometric input: the paper defines the volume
    axiomatically (§1(a)(i)), and this scaling law is the axiom's
    archimedean content at infinite places. -/
structure ArchimedeanScalingLaw
    (finiteI : AdditiveIntersection (FiniteWeilFormal Prime))
    (degree : FiniteWeilFormal Prime →+ ℝ)
    (omega : FormalArakelovDivisor Prime (NumberField.InfinitePlace K))
    (chi : FormalArakelovDivisor Prime (NumberField.InfinitePlace K) → ℝ) where
  chi_scale : ∀ (d : FormalArakelovDivisor Prime (NumberField.InfinitePlace K))
    (v : NumberField.InfinitePlace K) (r : ℝ),
    chi (d + singleInfFibre (Prime := Prime) v r) - chi d
      = 1 / 2 * (2 * degree d.1 - degree omega.1) * ((v.mult : ℝ) * r)

/-- The scaling law yields the `match_inf` condition for the infinite move:
    the defect-invariance hypothesis is exactly the archimedean scaling law,
    given the §2 pairing. -/
theorem scalingLaw_gives_match
    (finiteI : AdditiveIntersection (FiniteWeilFormal Prime))
    (degree : FiniteWeilFormal Prime →+ ℝ)
    (omega : FormalArakelovDivisor Prime (NumberField.InfinitePlace K))
    (chi : FormalArakelovDivisor Prime (NumberField.InfinitePlace K) → ℝ)
    (L : ArchimedeanScalingLaw finiteI degree omega chi)
    (d : FormalArakelovDivisor Prime (NumberField.InfinitePlace K))
    (v : NumberField.InfinitePlace K) (r : ℝ) :
    let I := arakelovInfinityExtension finiteI degree
    let F := singleInfFibre (Prime := Prime) v r
    chi (d + F) - chi d
      = 1 / 2 * (I.pair (d + F) (d + F - omega) - I.pair d (d - omega)) := by
  intro I F
  rw [L.chi_scale d v r, inf_move_pair_increment finiteI degree omega d v r]
  ring

end ArithCoh.Faltings.Calculus
