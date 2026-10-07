import RequestProject.Parshin.PrymDoubleConic.PolynomialGrowth
import RequestProject.Parshin.AllPrime.Comparison

/-!
One fixed vertical Cartier system for the four actual divisor/line pairs.
The standard geometric realization supplies the local section-order equality
on traits. Neither a uniform comparison bound nor any final slope estimate
is a field of these structures. All mass definitions include normalization
by the extension degree. Coefficients belong to one fixed model, before n
or the stable-reduction extension is chosen.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymDoubleConic

inductive ComparisonPair
  | boundary | petri | hodge | separating
  deriving DecidableEq, Fintype

def horizontalValue : ComparisonPair → ℕ → ℤ
  | .boundary, n => boundaryPolynomial.eval (n : ℤ)
  | .petri, n => n
  | .hodge, n => (n : ℤ)^3
  | .separating, _ => 1

/-- These are the degrees of the explicit section pairs: the boundary
polynomial, the Petri coordinate s, the Hodge infinity frame, and the
purely vertical separating discrepancy. They are not stable invariants. -/
def horizontalDegree : ComparisonPair → ℕ
  | .boundary => 26
  | .petri => 1
  | .hodge => 3
  | .separating => 0

theorem horizontalDegree_boundary_eq_natDegree :
    horizontalDegree .boundary = boundaryPolynomial.natDegree := by
  simp [horizontalDegree, boundaryPolynomial_natDegree]

variable {E V : Type*} [DecidableEq E]
  [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V]

structure FixedComparisonModel (E V : Type*) [DecidableEq E]
    [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V] where
  order : E → V →+ ℤ
  prime : E → ℕ
  multiplicity : E → ℤ
  fiber : ℕ → V
  vertical : ComparisonPair → V
  coefficient : ComparisonPair → E →₀ ℤ
  coefficient_eq : ∀ j e, order e (vertical j) = coefficient j e
  multiplicity_pos : ∀ e, 0 < multiplicity e
  fiber_order : ∀ e p, order e (fiber p) = if prime e = p then multiplicity e else 0
  normal_effective : ∀ z : V, (∀ e, 0 ≤ order e z) → 0 ≤ z
  support_prime : ∀ j p, p ∈ AllPrime.primeSupport (coefficient j) prime → p.Prime

namespace FixedComparisonModel
variable (M : FixedComparisonModel E V)

def errorConstant (j : ComparisonPair) : ℝ :=
  AllPrime.modelConstant (M.coefficient j) M.prime

theorem errorConstant_nonnegative (j : ComparisonPair) : 0 ≤ M.errorConstant j :=
  AllPrime.modelConstant_nonnegative _ _ (M.support_prime j)

/-- One lifted arithmetic specialization, allowing varying finite extensions.
The local orders belong to the actual line/divisor pair under its fixed-model
comparison. The local equality keeps the same section at finite places.
The field degree identity is supplied by the standard arithmetic realization. -/
structure Specialization (n : ℕ) (F : Type*) where
  degree : ℕ
  degree_pos : 0 < degree
  primes : Finset ℕ
  places : ℕ → Finset F
  pullback : ℕ → F → V →+ ℤ
  ramification : ℕ → F → ℕ
  residueDegree : ℕ → F → ℕ
  localOrder : ComparisonPair → ℕ → F → ℝ
  primes_prime : ∀ p ∈ primes, p.Prime
  contains_horizontal : ∀ j, (horizontalValue j n).natAbs.primeFactors ⊆ primes
  contains_vertical : ∀ j, AllPrime.primeSupport (M.coefficient j) M.prime ⊆ primes
  effective_pullback : ∀ p ∈ primes, ∀ w ∈ places p, ∀ z, 0 ≤ z → 0 ≤ pullback p w z
  pullback_fiber : ∀ p ∈ primes, ∀ w ∈ places p, ∀ q,
    pullback p w (M.fiber q) = if q = p then (ramification p w : ℤ) else 0
  extension_degree : ∀ p ∈ primes,
    ∑ w ∈ places p, ramification p w * residueDegree p w = degree
  local_comparison : ∀ j p, p ∈ primes → ∀ w, w ∈ places p →
    localOrder j p w = (ramification p w : ℝ) *
      (padicValInt p (horizontalValue j n) : ℝ) + (pullback p w (M.vertical j) : ℝ)

namespace Specialization
variable {M} {n : ℕ} {F : Type*} (S : M.Specialization n F)

/-- The normalized finite mass, defined from local orders, not assigned a
comparison bound. -/
def mass (j : ComparisonPair) : ℝ :=
  ∑ p ∈ S.primes,
    ((∑ w ∈ S.places p, S.localOrder j p w * (S.residueDegree p w : ℝ)) /
      (S.degree : ℝ)) * Real.log p

theorem mass_comparison (j : ComparisonPair) (hN : horizontalValue j n ≠ 0) :
    |S.mass j - Real.log (|(horizontalValue j n : ℝ)|)| ≤ M.errorConstant j := by
  exact AllPrime.boundary_comparison M.order M.prime M.multiplicity M.fiber
    (M.vertical j) (M.coefficient j) (M.coefficient_eq j) M.multiplicity_pos
    M.fiber_order M.normal_effective S.primes S.places S.pullback
    S.ramification S.residueDegree S.degree_pos hN S.primes_prime
    (S.contains_horizontal j) (S.contains_vertical j) S.effective_pullback
    S.pullback_fiber S.extension_degree (S.local_comparison j) rfl

theorem petri_comparison (hn : 12 ≤ n) :
    |S.mass .petri - Real.log (n : ℝ)| ≤ M.errorConstant .petri := by
  have hn0 : (0 : ℤ) < n := by exact_mod_cast (by omega : 0 < n)
  simpa [horizontalValue, abs_of_pos (by exact_mod_cast hn0 : (0 : ℝ) < n)]
    using S.mass_comparison .petri (by simpa [horizontalValue] using ne_of_gt hn0)

theorem hodge_comparison (hn : 12 ≤ n) :
    |S.mass .hodge - 3 * Real.log (n : ℝ)| ≤ M.errorConstant .hodge := by
  have hn0 : (0 : ℤ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  simpa [horizontalValue, Int.cast_pow, abs_of_pos (pow_pos hnR 3), Real.log_pow]
    using S.mass_comparison .hodge (by
      dsimp [horizontalValue]
      exact pow_ne_zero 3 (ne_of_gt hn0))

theorem separating_comparison : |S.mass .separating| ≤ M.errorConstant .separating := by
  simpa [horizontalValue] using S.mass_comparison .separating (by simp [horizontalValue])

end Specialization
end FixedComparisonModel
end ArithCoh.Parshin.PrymDoubleConic
