import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

noncomputable section
namespace ArithCoh.Parshin.AbelJacobiContact
open PowerSeries

variable {K : Type*} [Field K]

/-- Coefficient of du after the ramified coordinate substitution x=a₀+u². -/
def rhoSeries (a₀ a b : K) : PowerSeries K :=
  X * (C (2 * (a - b)) * (C (a₀ - a) + X ^ 2)⁻¹ *
    (C (a₀ - b) + X ^ 2)⁻¹)

theorem rhoSeries_zero (a₀ a b : K) : coeff 0 (rhoSeries a₀ a b) = 0 := by
  simp [rhoSeries]

theorem rhoSeries_linear (a₀ a b : K) :
    coeff 1 (rhoSeries a₀ a b) = 2 * (a - b) / ((a₀ - a) * (a₀ - b)) := by
  rw [rhoSeries, coeff_succ_X_mul]
  simp [coeff_zero_eq_constantCoeff_apply]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem rhoSeries_simple_zero (a₀ a b : K)
    (h2 : (2 : K) ≠ 0) (hab : a - b ≠ 0)
    (ha : a₀ - a ≠ 0) (hb : a₀ - b ≠ 0) :
    ∃ U : PowerSeries K, IsUnit U ∧ rhoSeries a₀ a b = X * U := by
  refine ⟨_, ?_, rfl⟩
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp only [map_mul, map_add, constantCoeff_C, constantCoeff_inv,
    map_pow, constantCoeff_X, zero_pow (by decide : 2 ≠ 0), add_zero]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hab)
    (inv_ne_zero ha)) (inv_ne_zero hb))

/-- At a common other branch point, two obstruction expressions differ by a unit.
This concerns the explicitly constructed formal series, not an unconstructed
relative Jacobian incidence divisor. -/
theorem rhoSeries_unit_comparison (a₀ a b c d : K)
    (h2 : (2 : K) ≠ 0) (hab : a - b ≠ 0) (hcd : c - d ≠ 0)
    (ha : a₀ - a ≠ 0) (hb : a₀ - b ≠ 0)
    (hc : a₀ - c ≠ 0) (hd : a₀ - d ≠ 0) :
    ∃ U : (PowerSeries K)ˣ, rhoSeries a₀ a b = U * rhoSeries a₀ c d := by
  obtain ⟨A, hA, eA⟩ := rhoSeries_simple_zero a₀ a b h2 hab ha hb
  obtain ⟨B, hB, eB⟩ := rhoSeries_simple_zero a₀ c d h2 hcd hc hd
  obtain ⟨u, rfl⟩ := hA
  obtain ⟨v, rfl⟩ := hB
  refine ⟨u * v⁻¹, ?_⟩
  rw [eA, eB]
  simp only [Units.val_mul]
  calc
    X * (u : PowerSeries K) = (u : PowerSeries K) * X := mul_comm _ _
    _ = (u : PowerSeries K) * X * ((v⁻¹ * v : (PowerSeries K)ˣ) : PowerSeries K) := by simp
    _ = (u : PowerSeries K) * ((v⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) *
        (X * (v : PowerSeries K)) := by simp only [Units.val_mul]; ring

/-- Actual formal coefficient of (du)³ after cancelling u² in y². -/
def exampleWronskian : PowerSeries ℚ :=
  X * (C 8 * ((X ^ 2 - C 1) * (X ^ 2 - C 2) * (X ^ 2 - C 3) *
    (X ^ 2 - C 4) * (X ^ 2 - C 5))⁻¹)

theorem example_rho_linear : coeff 1 (rhoSeries (0 : ℚ) 1 2) = -1 := by
  rw [rhoSeries_linear]
  norm_num

theorem example_wr_zero : coeff 0 exampleWronskian = 0 := by
  simp [exampleWronskian]

theorem example_wr_linear : coeff 1 exampleWronskian = -1 / 15 := by
  rw [exampleWronskian, coeff_succ_X_mul]
  norm_num [coeff_zero_eq_constantCoeff_apply]

theorem example_leading_ratio :
    coeff 1 (rhoSeries (0 : ℚ) 1 2) / coeff 1 exampleWronskian = 15 := by
  rw [example_rho_linear, example_wr_linear]
  norm_num

end ArithCoh.Parshin.AbelJacobiContact
