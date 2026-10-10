import RequestProject.Faltings.WeightedProjectionBound
import Mathlib.Tactic

/-!
# Full finite-cycle projection operator from Faltings (2021), Lemma 2

Reuse the actual unit-current construction and uniform basis bound of
WeightedProjectionBound. Assemble the flow projections into a linear
operator on the finite oriented edge space, and derive:
- image divergence zero;
- exact weighted orthogonality of the residual to every cycle;
- identity on the cycle subspace, hence idempotence;
- a uniform ordinary-coordinate operator bound 2*||x||_1, independent
  of every positive edge length and arbitrary cycle rank.

The existing UnitPoissonSystem is a specified solved Poisson producer,
not an existence theorem. Constructing it from graph connectedness and
realizing the finite cycles as periods of a degenerating curve remain
separate obligations.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Degeneration

open ArithCoh.Parshin
open ArithCoh.Parshin.Envelope
open ArithCoh.Parshin.PrymCommonCover

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The actual linear extension of the proved basis-cycle projections. -/
def weightedCycleOperator (src dst : E → V) (length : E → ℝ)
    (U : UnitPoissonSystem src dst length) (x : E → ℝ) : E → ℝ :=
  weightedFlow x (fun e => projectionBasisFlow src dst length U e)

/-- Existing coordinate delta flows form the standard basis of all
edge vectors; no spanning assumption is supplied. -/
theorem edgeUnitFlow_expansion (x : E → ℝ) (a : E) :
    (∑ e : E, x e * edgeUnitFlow e a) = x a := by
  classical
  simp [edgeUnitFlow, eq_comm]

/-- Every output of the constructed projection is an actual cycle. -/
theorem weightedCycleOperator_divergence_zero
    (src dst : E → V) (length : E → ℝ)
    (U : UnitPoissonSystem src dst length) (x : E → ℝ) (v : V) :
    divergence src dst (weightedCycleOperator src dst length U x) v = 0 := by
  change divergence src dst
      (weightedFlow x (fun e => projectionBasisFlow src dst length U e)) v = 0
  rw [divergence_weighted]
  simp [projectionBasisFlow_divergence_zero]

/-- The residual is explicitly the weighted sum of solved electrical
flows; this equality is proved from coordinate delta expansion. -/
theorem weightedCycleOperator_residual
    (src dst : E → V) (length : E → ℝ)
    (U : UnitPoissonSystem src dst length) (x : E → ℝ) (a : E) :
    x a - weightedCycleOperator src dst length U x a =
      ∑ e : E, x e * current src dst length
        (U.potential (src e) (dst e)) a := by
  calc
    _ = (∑ e : E, x e * edgeUnitFlow e a) -
          (∑ e : E, x e * projectionBasisFlow src dst length U e a) := by
      rw [edgeUnitFlow_expansion]
      rfl
    _ = _ := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro e _
      unfold projectionBasisFlow
      ring

/-- The residual of the constructed operator is s-orthogonal to every
actual graph cycle; this uses the existing discrete Green identity,
not a supplied orthogonal-projection axiom. -/
theorem weightedCycleOperator_residual_orthogonal
    (src dst : E → V) (length : E → ℝ)
    (hLength : ∀ e, length e ≠ 0)
    (U : UnitPoissonSystem src dst length)
    (x cycle : E → ℝ)
    (hCycle : ∀ v, divergence src dst cycle v = 0) :
    (∑ a : E, length a *
       (x a - weightedCycleOperator src dst length U x a) * cycle a) = 0 := by
  have hPair (e : E) :
      (∑ a : E, length a *
        current src dst length (U.potential (src e) (dst e)) a *
          cycle a) = 0 := by
    rw [weighted_pairing src dst length hLength]
    simp [hCycle]
  calc
    (∑ a : E, length a *
       (x a - weightedCycleOperator src dst length U x a) * cycle a) =
      ∑ a : E, ∑ e : E,
        x e * (length a * current src dst length
          (U.potential (src e) (dst e)) a * cycle a) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [weightedCycleOperator_residual]
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ = ∑ e : E, ∑ a : E, x e *
          (length a * current src dst length
            (U.potential (src e) (dst e)) a * cycle a) := Finset.sum_comm
    _ = ∑ e : E, x e * (∑ a : E, length a *
          current src dst length (U.potential (src e) (dst e)) a * cycle a) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.mul_sum]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro e _
      rw [hPair, mul_zero]

/-- Strict positivity of the lengths implies that a flow with zero
weighted square energy is the zero flow. -/
private theorem weightedEnergy_zero_implies_zero
    (length : E → ℝ) (hLength : ∀ e, 0 < length e)
    (x : E → ℝ)
    (hEnergy : (∑ e : E, length e * (x e)^2) = 0) :
    x = 0 := by
  have hTerms := (Finset.sum_eq_zero_iff_of_nonneg
      (fun e (_ : e ∈ Finset.univ) =>
        mul_nonneg (le_of_lt (hLength e)) (sq_nonneg (x e)))).mp hEnergy
  funext e
  have hTerm := hTerms e (Finset.mem_univ e)
  have hSquare : (x e)^2 = 0 :=
    (mul_eq_zero.mp hTerm).resolve_left (ne_of_gt (hLength e))
  exact (sq_eq_zero_iff.mp hSquare)

/-- A cycle is fixed by the constructed operator. The proof applies
orthogonality to the residual itself and uses positive energy to prove
its vanishing: no projection identity is assumed. -/
theorem weightedCycleOperator_fix_cycle
    (src dst : E → V) (length : E → ℝ)
    (hLength : ∀ e, 0 < length e)
    (U : UnitPoissonSystem src dst length)
    (x : E → ℝ)
    (hCycle : ∀ v, divergence src dst x v = 0) :
    weightedCycleOperator src dst length U x = x := by
  let z : E → ℝ := fun a => x a - weightedCycleOperator src dst length U x a
  have hzCycle : ∀ v, divergence src dst z v = 0 := by
    intro v
    change divergence src dst
      (fun a => x a - weightedCycleOperator src dst length U x a) v = 0
    rw [divergence_sub, hCycle v, weightedCycleOperator_divergence_zero]
    ring
  have hOrth := weightedCycleOperator_residual_orthogonal src dst length
    (fun e => ne_of_gt (hLength e)) U x z hzCycle
  have hEnergy : (∑ e : E, length e * (z e)^2) = 0 := by
    calc
      _ = ∑ e : E, length e *
          (x e - weightedCycleOperator src dst length U x e) * z e := by
        apply Finset.sum_congr rfl
        intro e _
        dsimp [z]
        ring
      _ = 0 := hOrth
  have hz : z = 0 := weightedEnergy_zero_implies_zero length hLength z hEnergy
  funext e
  have he : z e = 0 := congrFun hz e
  change x e - weightedCycleOperator src dst length U x e = 0 at he
  exact (sub_eq_zero.mp he).symm

/-- The actual finite operator is idempotent (a projection), because
every output is a cycle and every cycle is fixed. -/
theorem weightedCycleOperator_idempotent
    (src dst : E → V) (length : E → ℝ)
    (hLength : ∀ e, 0 < length e)
    (U : UnitPoissonSystem src dst length) (x : E → ℝ) :
    weightedCycleOperator src dst length U
      (weightedCycleOperator src dst length U x) =
        weightedCycleOperator src dst length U x := by
  apply weightedCycleOperator_fix_cycle src dst length hLength U
  exact weightedCycleOperator_divergence_zero src dst length U x

/-- Uniform projection estimate for all edge vectors, extending the
basis bound to an ordinary l1-to-coordinate bound. This estimate is
independent of all positive lengths and of the graph's cycle rank. -/
theorem weightedCycleOperator_abs_le
    (src dst : E → V) (length : E → ℝ)
    (hLength : ∀ e, 0 < length e)
    (U : UnitPoissonSystem src dst length) (x : E → ℝ) (a : E) :
    |weightedCycleOperator src dst length U x a| ≤
      2 * (∑ e : E, |x e|) := by
  have hPoint (e : E) :
      |x e * projectionBasisFlow src dst length U e a| ≤
        |x e| * 2 := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (projectionBasisFlow_abs_le_two src dst length hLength U e a)
      (abs_nonneg _)
  unfold weightedCycleOperator weightedFlow
  calc
    |∑ e : E, x e * projectionBasisFlow src dst length U e a| ≤
      ∑ e : E, |x e * projectionBasisFlow src dst length U e a| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e : E, |x e| * 2 :=
      Finset.sum_le_sum (fun e _ => hPoint e)
    _ = 2 * (∑ e : E, |x e|) := by
      rw [← Finset.sum_mul]
      ring

/-- The projection is additive, because it is assembled from actual
linear combinations of the edge basis flows. -/
theorem weightedCycleOperator_add
    (src dst : E → V) (length : E → ℝ)
    (U : UnitPoissonSystem src dst length) (x y : E → ℝ) :
    weightedCycleOperator src dst length U (x + y) =
      weightedCycleOperator src dst length U x +
        weightedCycleOperator src dst length U y := by
  funext a
  change (∑ e : E, (x e + y e) * projectionBasisFlow src dst length U e a) =
      (∑ e : E, x e * projectionBasisFlow src dst length U e a) +
        (∑ e : E, y e * projectionBasisFlow src dst length U e a)
  simp only [add_mul, Finset.sum_add_distrib]

/-- Real scalar linearity of the explicit graph projection. -/
theorem weightedCycleOperator_smul
    (src dst : E → V) (length : E → ℝ)
    (U : UnitPoissonSystem src dst length) (c : ℝ) (x : E → ℝ) :
    weightedCycleOperator src dst length U (c • x) =
      c • weightedCycleOperator src dst length U x := by
  funext a
  change (∑ e : E, (c * x e) * projectionBasisFlow src dst length U e a) =
      c * (∑ e : E, x e * projectionBasisFlow src dst length U e a)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- An actual linear map, rather than only a pointwise projected-flow
formula. Its range is the graph-cycle subspace. -/
def weightedCycleLinear
    (src dst : E → V) (length : E → ℝ)
    (U : UnitPoissonSystem src dst length) :
    (E → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun := weightedCycleOperator src dst length U
  map_add' := weightedCycleOperator_add src dst length U
  map_smul' := weightedCycleOperator_smul src dst length U

/-- The projection's range is exactly the divergence-zero cycle space.
Both inclusions are proved, relying on the previous strict-energy
identity-on-cycles theorem. -/
theorem weightedCycleOperator_range_iff_cycle
    (src dst : E → V) (length : E → ℝ)
    (hLength : ∀ e, 0 < length e)
    (U : UnitPoissonSystem src dst length) (y : E → ℝ) :
    y ∈ Set.range (weightedCycleOperator src dst length U) ↔
      ∀ v, divergence src dst y v = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact weightedCycleOperator_divergence_zero src dst length U x
  · intro hy
    exact ⟨y, weightedCycleOperator_fix_cycle src dst length hLength U y hy⟩

end ArithCoh.Faltings.Degeneration
