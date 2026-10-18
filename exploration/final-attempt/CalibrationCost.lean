import DefectAlgebra

/-!
# Cost of cancelling the native pilot coefficient

These are scalar identities about the existing numerical reduction. They do not
assert that a particular region realizes a volume or that every modification of
the IUT construction must have this cost. They check the proposed direct repair:
cancel the difference between the two negative pilot coefficients, then charge
the cancellation consistently in the upper bound or as an additive defect.
-/

namespace Iut.DefectRoute.FinalAttempt

/-- The difference of the theta and q-pilot coefficients. -/
noncomputable def pilotGap (ℓ : ℝ) : ℝ := (ℓ ^ 2 + ℓ - 12) / (24 * ℓ)

lemma pilotGap_eq {ℓ : ℝ} (hℓ : 7 ≤ ℓ) :
    pilotGap ℓ = (ℓ + 1) / 24 - 1 / (2 * ℓ) := by
  have hℓne : ℓ ≠ 0 := ne_of_gt (by linarith)
  unfold pilotGap
  field_simp [hℓne]
  ring

/-- Charging exactly the coefficient cancellation as a defect consumes the
entire `Q / 6` term in the height inequality. -/
theorem calibration_consumes_height {ℓ Q : ℝ} (hℓ : 7 ≤ ℓ) :
    4 * ℓ * (pilotGap ℓ * Q) / (ℓ ^ 2 + ℓ - 12) = Q / 6 := by
  have hℓne : ℓ ≠ 0 := ne_of_gt (by linarith)
  have hsne : ℓ ^ 2 + ℓ - 12 ≠ 0 := ne_of_gt (degree_pos hℓ)
  unfold pilotGap
  calc
    _ = (4 * ℓ / (24 * ℓ)) * Q *
        ((ℓ ^ 2 + ℓ - 12) / (ℓ ^ 2 + ℓ - 12)) := by ring
    _ = (4 * ℓ / (24 * ℓ)) * Q := by rw [div_self hsne, mul_one]
    _ = Q / 6 := by
      field_simp [hℓne]
      ring

/-- A larger cancellation costs at least the whole height term, for `Q ≥ 0`. -/
theorem larger_calibration_consumes_height {ℓ Q κ : ℝ} (hℓ : 7 ≤ ℓ)
    (hQ : 0 ≤ Q) (hκ : pilotGap ℓ ≤ κ) :
    Q / 6 ≤ 4 * ℓ * (κ * Q) / (ℓ ^ 2 + ℓ - 12) := by
  rw [← calibration_consumes_height (Q := Q) hℓ]
  apply div_le_div_of_nonneg_right _ (degree_pos hℓ).le
  apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκ hQ)
  have hℓpos : 0 < ℓ := by linarith
  positivity

/-- If the cancellation is charged by changing the local upper coefficient,
the resulting two-sided comparison has no positive coefficient of `Q`. -/
theorem shifted_upper_has_no_gain {ℓ κ : ℝ} (hℓ : 7 ≤ ℓ)
    (hκ : pilotGap ℓ ≤ κ) : (ℓ + 1) / 24 - κ - 1 / (2 * ℓ) ≤ 0 := by
  have hgap := pilotGap_eq hℓ
  linarith

end Iut.DefectRoute.FinalAttempt
