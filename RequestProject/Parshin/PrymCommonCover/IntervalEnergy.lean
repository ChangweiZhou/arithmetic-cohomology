import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace ArithCoh.Parshin.PrymCommonCover.BoundaryGraphs

/-! Actual interval integrals and weighted-graph genus/mass arithmetic.
Identification with a geometric admissible measure is a separate input. -/

/-- Integral of the square of an actual affine derivative. -/
theorem affine_gradient_energy (ℓ A B : ℝ) (hℓ : ℓ ≠ 0) :
    (∫ x in (0 : ℝ)..ℓ, (-A + (A + B) * x / ℓ) ^ 2) =
      ℓ / 3 * (A ^ 2 - A * B + B ^ 2) := by
  have hpoly : (fun x : ℝ => (-A + (A + B) * x / ℓ) ^ 2) =
      (fun x => A ^ 2 + (-2 * A * (A + B) / ℓ) * x +
        ((A + B) ^ 2 / ℓ ^ 2) * x ^ 2) := by
    funext x
    ring
  rw [hpoly, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  · simp only [sub_zero, smul_eq_mul]
    norm_num
    field_simp [hℓ]
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem separating_probability_energy (ℓ : ℝ) (hℓ : ℓ ≠ 0) :
    (∫ x in (0 : ℝ)..ℓ, ((9 : ℝ) - 15 * x / ℓ) ^ 2 / 43 ^ 2) =
      21 * ℓ / 1849 := by
  have h := affine_gradient_energy ℓ (-9 / 43) (-6 / 43) hℓ
  have hi : (fun x : ℝ => (9 - 15 * x / ℓ) ^ 2 / 43 ^ 2) =
      (fun x => (-(-9 / 43) + (-9 / 43 + -6 / 43) * x / ℓ) ^ 2) := by
    funext x
    ring
  rw [hi, h]
  ring

theorem nonseparating_probability_energy (ℓ : ℝ) (hℓ : ℓ ≠ 0) :
    (∫ x in (0 : ℝ)..ℓ, ((4 : ℝ) / 43 * (x / ℓ - 1 / 2)) ^ 2) =
      4 * ℓ / 5547 := by
  have h := affine_gradient_energy ℓ (2 / 43) (2 / 43) hℓ
  have hi : (fun x : ℝ => (4 / 43 * (x / ℓ - 1 / 2)) ^ 2) =
      (fun x => (-(2 / 43) + (2 / 43 + 2 / 43) * x / ℓ) ^ 2) := by
    funext x
    ring
  rw [hi, h]
  ring

theorem interval_probability_energy_nonnegative (ℓ A B : ℝ) (hℓ : 0 ≤ ℓ) :
    0 ≤ ℓ / 3 * (A ^ 2 - A * B + B ^ 2) := by
  have hp : 0 ≤ A ^ 2 - A * B + B ^ 2 := by
    nlinarith [sq_nonneg (A - B), sq_nonneg A, sq_nonneg B]
  exact mul_nonneg (div_nonneg hℓ (by norm_num)) hp

/-- The same weighted-graph genus count applies to every separating genus
split. This identity is independent of genus-three numerical substitutions. -/
theorem general_separating_genus (m n h k : ℤ) :
    (m * n - m - n + 1) + m * (n * (h - 1) + 1) + n * (m * (k - 1) + 1) =
      m * n * (h + k - 1) + 1 := by ring

def generalSeparatingGenus (m n h k : ℝ) : ℝ := m * n * (h + k - 1) + 1
def generalLeftMass (m n h k : ℝ) : ℝ :=
  m * (n * (h - 1) + 1) / generalSeparatingGenus m n h k
def generalRightMass (m n h k : ℝ) : ℝ :=
  n * (m * (k - 1) + 1) / generalSeparatingGenus m n h k
def generalEdgeMass (m n h k : ℝ) : ℝ :=
  (m - 1) * (n - 1) / generalSeparatingGenus m n h k

theorem general_probability_mass (m n h k : ℝ)
    (hG : generalSeparatingGenus m n h k ≠ 0) :
    generalLeftMass m n h k + generalRightMass m n h k + generalEdgeMass m n h k = 1 := by
  unfold generalLeftMass generalRightMass generalEdgeMass
  field_simp [hG]
  unfold generalSeparatingGenus
  ring

theorem general_probability_charge (m n h k : ℝ)
    (hG : generalSeparatingGenus m n h k ≠ 0) (hg : h + k ≠ 0) :
    (generalLeftMass m n h k - h / (h + k)) +
      (generalRightMass m n h k - k / (h + k)) + generalEdgeMass m n h k = 0 := by
  have hm := general_probability_mass m n h k hG
  have ht : h / (h + k) + k / (h + k) = 1 := by field_simp [hg]
  linarith

theorem genus_three_probability_masses :
    generalLeftMass 16 4 1 2 = 16 / 129 ∧
    generalRightMass 16 4 1 2 = 68 / 129 ∧ generalEdgeMass 16 4 1 2 = 15 / 43 := by
  norm_num [generalLeftMass, generalRightMass, generalEdgeMass, generalSeparatingGenus]

theorem separating_normalized_probability_energy (ℓ : ℝ) (hℓ : ℓ ≠ 0) :
    ((∫ x in (0 : ℝ)..ℓ, ((9 : ℝ) - 15 * x / ℓ) ^ 2 / 43 ^ 2) / 64) =
      21 * ℓ / 118336 := by rw [separating_probability_energy ℓ hℓ]; ring

theorem nonseparating_normalized_probability_energy (ℓ : ℝ) (hℓ : ℓ ≠ 0) :
    ((∫ x in (0 : ℝ)..ℓ, ((4 : ℝ) / 43 * (x / ℓ - 1 / 2)) ^ 2) / 64) =
      ℓ / 88752 := by rw [nonseparating_probability_energy ℓ hℓ]; ring

end ArithCoh.Parshin.PrymCommonCover.BoundaryGraphs
