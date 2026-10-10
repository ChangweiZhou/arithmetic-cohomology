import RequestProject.Faltings.GreenInsertion
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Faltings (1984), Theorem 1(iii): existence and uniqueness of the
# finite reduced-divisor Green insertion metric primitive

Faltings, Calculus on Arithmetic Surfaces, pp. 395–396: the determinant
metric is propagated by point insertion, and path independence is
derived from G(P,Q)=G(Q,P).

The already verified GreenInsertion.lean proves a TWO-POINT
commutator. This module goes further and constructs the unique
GLOBAL potential on every *finite reduced effective divisor* S,
from the explicit off-diagonal Green kernel. No metric assignment,
insertion isometry, or pairwise path-independence statement is an
assumption for the constructed potential.

Diagonal values are deliberately ignored: the actual Arakelov
Green function vanishes on the diagonal and log G(P,P) is singular.
Accordingly the input logarithmic kernel is used only when P≠Q,
and insertion must add a NEW point p∉S.

This is the finite-point analytic NUMERICAL ingredient, not the
metrized determinant of cohomology itself. Actual Green functions
on a Riemann surface, their canonical curvature/mean-zero
normalization, theta descent, the determinant-line isomorphism,
and its geometric metric isometry still require independent proofs.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

variable {P : Type*} [DecidableEq P]

/-- Off-diagonal Green log kernel; no fictitious diagonal regularization
is used to evaluate a singular logarithm at equal points. -/
def offDiagonalLogKernel (g : P → P → ℝ) (p q : P) : ℝ :=
  if p = q then 0 else g p q

@[simp] theorem offDiagonalLogKernel_self (g : P → P → ℝ) (p : P) :
    offDiagonalLogKernel g p p = 0 := by
  simp [offDiagonalLogKernel]

theorem offDiagonalLogKernel_symmetric
    (g : P → P → ℝ) (hSym : ∀ p q, g p q = g q p)
    (p q : P) :
    offDiagonalLogKernel g p q = offDiagonalLogKernel g q p := by
  by_cases h : p = q
  · subst q
    rfl
  · simp [offDiagonalLogKernel, h, Ne.symm h, hSym]

/-- Genuine explicit off-diagonal pair potential on a finite reduced
effective divisor, with each unordered pair counted exactly once. -/
def reducedGreenLogMetric (g : P → P → ℝ) (S : Finset P) : ℝ :=
  (1 / 2 : ℝ) * (∑ p ∈ S, ∑ q ∈ S, offDiagonalLogKernel g p q)

@[simp] theorem reducedGreenLogMetric_empty (g : P → P → ℝ) :
    reducedGreenLogMetric g (∅ : Finset P) = 0 := by
  simp [reducedGreenLogMetric]

/-- EXACT insertion recurrence, proved from the explicit double sum.
The symmetric Green kernel is the only nontrivial analytic premise.
No insertion compatibility is assumed. -/
theorem reducedGreenLogMetric_insert
    (g : P → P → ℝ) (hSym : ∀ p q, g p q = g q p)
    (S : Finset P) (p : P) (hp : p ∉ S) :
    reducedGreenLogMetric g (insert p S) =
      reducedGreenLogMetric g S +
        ∑ q ∈ S, g p q := by
  have hSum :
      (∑ x ∈ insert p S, ∑ y ∈ insert p S,
        offDiagonalLogKernel g x y) =
        offDiagonalLogKernel g p p +
        (∑ y ∈ S, offDiagonalLogKernel g p y) +
        (∑ x ∈ S, offDiagonalLogKernel g x p) +
        (∑ x ∈ S, ∑ y ∈ S, offDiagonalLogKernel g x y) := by
    simp only [Finset.sum_insert hp, Finset.sum_add_distrib]
    ring
  have hSwap :
      (∑ x ∈ S, offDiagonalLogKernel g x p) =
        ∑ x ∈ S, offDiagonalLogKernel g p x := by
    apply Finset.sum_congr rfl
    intro x hx
    exact offDiagonalLogKernel_symmetric g hSym x p
  have hOff :
      (∑ q ∈ S, offDiagonalLogKernel g p q) =
        ∑ q ∈ S, g p q := by
    apply Finset.sum_congr rfl
    intro q hq
    have hne : p ≠ q := by
      intro hpq
      subst q
      exact hp hq
    simp [offDiagonalLogKernel, hne]
  unfold reducedGreenLogMetric
  rw [hSum, offDiagonalLogKernel_self, hSwap, hOff]
  ring

/-- The insertion formula has a global solution. Equivalently, the
Green insertion one-form on reduced finite divisors is exact. -/
theorem exists_reducedGreenInsertionPrimitive
    (g : P → P → ℝ) (hSym : ∀ p q, g p q = g q p) :
    ∃ F : Finset P → ℝ,
      F ∅ = 0 ∧ ∀ (S : Finset P) (p : P), p ∉ S →
        F (insert p S) = F S + ∑ q ∈ S, g p q := by
  refine ⟨reducedGreenLogMetric g, reducedGreenLogMetric_empty g, ?_⟩
  intro S p hp
  exact reducedGreenLogMetric_insert g hSym S p hp

/-- Uniqueness, modulo one globally chosen scalar, of the finite reduced
divisor metric primitive with the source's point-insertion recurrence. -/
theorem reducedGreenInsertionPrimitive_unique
    (g : P → P → ℝ) (hSym : ∀ p q, g p q = g q p)
    (F : Finset P → ℝ) (c : ℝ)
    (hEmpty : F ∅ = c)
    (hInsert : ∀ S p, p ∉ S →
      F (insert p S) = F S + ∑ q ∈ S, g p q)
    (S : Finset P) :
    F S = c + reducedGreenLogMetric g S := by
  induction S using Finset.induction with
  | empty =>
      simpa [reducedGreenLogMetric] using hEmpty
  | @insert p S hp ih =>
      rw [hInsert S p hp, ih, reducedGreenLogMetric_insert g hSym S p hp]
      ring

/-- Conversely, a single-valued metric primitive obeying *both*
point-insertion orders forces Green symmetry OFF the diagonal.
This excludes artificial asymmetric metrics built by choosing an
arbitrary insertion order. -/
theorem greenSymmetry_necessary_for_insertionPrimitive
    (g : P → P → ℝ) (F : Finset P → ℝ)
    (hInsert : ∀ S p, p ∉ S →
      F (insert p S) = F S + ∑ q ∈ S, g p q)
    (p q : P) (hpq : p ≠ q) :
    g p q = g q p := by
  have hp : p ∉ (∅ : Finset P) := by simp
  have hq : q ∉ (∅ : Finset P) := by simp
  have hpq' : p ∉ ({q} : Finset P) := by simp [hpq]
  have hqp' : q ∉ ({p} : Finset P) := by simp [Ne.symm hpq]
  have heq :
      (insert p ({q} : Finset P)) =
        (insert q ({p} : Finset P)) := by
    ext x
    simp [or_comm]
  have h1 := hInsert ({q} : Finset P) p hpq'
  have h2 := hInsert ({p} : Finset P) q hqp'
  have h3 := hInsert (∅ : Finset P) p hp
  have h4 := hInsert (∅ : Finset P) q hq
  simp only [Finset.sum_singleton] at h1 h2
  simp only [Finset.sum_empty, add_zero, Finset.insert_empty] at h3 h4
  rw [heq] at h1
  linarith

/-- The constructed log potential yields an actual strictly positive
number at every finite reduced divisor. It is not an arbitrarily
supplied metric scalar. -/
def reducedGreenNormScale (g : P → P → ℝ) (S : Finset P) : ℝ :=
  Real.exp (reducedGreenLogMetric g S)

theorem reducedGreenNormScale_pos (g : P → P → ℝ) (S : Finset P) :
    0 < reducedGreenNormScale g S :=
  Real.exp_pos _

/-- Exact multiplicative insertion law for the constructed norm
scale. It is a direct consequence of the global potential and
symmetry, not an isometry hypothesis on a determinant-line map. -/
theorem reducedGreenNormScale_insert
    (g : P → P → ℝ) (hSym : ∀ p q, g p q = g q p)
    (S : Finset P) (p : P) (hp : p ∉ S) :
    reducedGreenNormScale g (insert p S) =
      reducedGreenNormScale g S *
        Real.exp (∑ q ∈ S, g p q) := by
  unfold reducedGreenNormScale
  rw [reducedGreenLogMetric_insert g hSym S p hp, Real.exp_add]

end ArithCoh.Faltings.Calculus
