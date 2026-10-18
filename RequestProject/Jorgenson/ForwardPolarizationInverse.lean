module

public import RequestProject.Jorgenson.ForwardFayDeterminant
public import RequestProject.Jorgenson.ForwardPlumbingParameter
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Jorgenson Proposition 2.2: correct inverse-polarization rate

In the manuscript's Proposition 2.2, the claimed O(|τ|) bound on
`M_τ - diag(M_0, 0)` is mathematically incompatible with
`M_τ = (Im Ω_τ)⁻¹`. The normal inverse entry decays as O(1/T),
where T = -log |τ|², and is generally NOT O(|τ|).

This module gives the actual algebraic two-by-two inverse coefficients,
including all four defining matrix-product equations, and retains the
normal inverse entry under a small entrywise perturbation of Im Ω.
It does not assert a period-family existence theorem or an asymptotic
false stronger than the exact reciprocal formula.

Source-level proof drafts; Lean compilation is pending.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardThetaGaussian

/-- Imaginary period block determinant in the Schur parametrization. -/
theorem periodImagBlock_det (a d κ : ℝ) :
    a * (a * d ^ 2 + κ) - (a * d) ^ 2 = a * κ := by
  ring

/-- Top-left coefficient of the polarization inverse. -/
def inversePolarization11 (a d κ : ℝ) : ℝ := a⁻¹ + d ^ 2 / κ

/-- Off-diagonal coefficient of the polarization inverse. -/
def inversePolarization12 (d κ : ℝ) : ℝ := -d / κ

/-- Bottom-right coefficient. This cannot decay faster than O(1/T). -/
def inversePolarization22 (κ : ℝ) : ℝ := κ⁻¹

/-- First of the four scalar equations determining the matrix inverse. -/
theorem inversePolarization_mul11 (a d κ : ℝ)
    (ha : a ≠ 0) (hκ : κ ≠ 0) :
    a * inversePolarization11 a d κ +
      (a * d) * inversePolarization12 d κ = 1 := by
  unfold inversePolarization11 inversePolarization12
  field_simp [ha, hκ]
  <;> ring

/-- Off-diagonal equation (row 1, column 2). -/
theorem inversePolarization_mul12 (a d κ : ℝ) (hκ : κ ≠ 0) :
    a * inversePolarization12 d κ +
      (a * d) * inversePolarization22 κ = 0 := by
  unfold inversePolarization12 inversePolarization22
  field_simp [hκ]
  <;> ring

/-- Off-diagonal equation (row 2, column 1). -/
theorem inversePolarization_mul21 (a d κ : ℝ)
    (ha : a ≠ 0) (hκ : κ ≠ 0) :
    (a * d) * inversePolarization11 a d κ +
      (a * d ^ 2 + κ) * inversePolarization12 d κ = 0 := by
  unfold inversePolarization11 inversePolarization12
  field_simp [ha, hκ]
  <;> ring

/-- Final diagonal equation (row 2, column 2). -/
theorem inversePolarization_mul22 (a d κ : ℝ) (hκ : κ ≠ 0) :
    (a * d) * inversePolarization12 d κ +
      (a * d ^ 2 + κ) * inversePolarization22 κ = 1 := by
  unfold inversePolarization12 inversePolarization22
  field_simp [hκ]
  <;> ring

/-- The upper-left deviation from the normalization's inverse is d²/κ. -/
theorem inversePolarization11_sub_reference (a d κ : ℝ) :
    inversePolarization11 a d κ - a⁻¹ = d ^ 2 / κ := by
  unfold inversePolarization11
  ring

/-- The actual perturbed inverse's (2,2) coefficient. -/
def perturbedInversePolarization22 (a d κ r s t : ℝ) : ℝ :=
  (a + r) / perturbedImagDeterminant a d κ r s t

/-- The exact model specialization of the perturbed inverse bottom entry. -/
theorem perturbedInversePolarization22_zero
    (a d κ : ℝ) (ha : a ≠ 0) (hκ : κ ≠ 0) :
    perturbedInversePolarization22 a d κ 0 0 0 = inversePolarization22 κ := by
  unfold perturbedInversePolarization22 inversePolarization22
    perturbedImagDeterminant
  rw [show (a + 0) * (a * d ^ 2 + κ + 0) - (a * d + 0) ^ 2 = a * κ by ring, add_zero]
  field_simp

/-- Exact difference formula; it retains the real perturbation terms. -/
theorem perturbedInversePolarization22_difference
    (a d κ r s t : ℝ)
    (hκ : κ ≠ 0)
    (hD : perturbedImagDeterminant a d κ r s t ≠ 0) :
    perturbedInversePolarization22 a d κ r s t - inversePolarization22 κ =
      (κ * r - (perturbedImagDeterminant a d κ r s t - a * κ)) /
      (κ * perturbedImagDeterminant a d κ r s t) := by
  unfold perturbedInversePolarization22 inversePolarization22
  field_simp [hκ, hD]
  <;> ring

/-- A perturbed genuine inverse retains the 1/κ normal scale.
The error budget is precisely the already proved five-term budget from
ForwardFayDeterminant, rather than an assumed inverse convergence. -/
theorem perturbedInversePolarization22_between
    (a d κ r s t δ : ℝ)
    (ha : 0 < a) (hκ : 0 < κ) (hδ : 0 ≤ δ)
    (hδa : 2 * δ ≤ a) (hr : |r| ≤ δ)
    (hbudget : 2 * periodDeterminantErrorBudget a d κ r s t ≤ a * κ) :
    1 / (3 * κ) ≤ perturbedInversePolarization22 a d κ r s t ∧
      perturbedInversePolarization22 a d κ r s t ≤ 3 / κ := by
  let D := perturbedImagDeterminant a d κ r s t
  have hpos : 0 < D :=
    perturbedImagDeterminant_pos_of_budget a d κ r s t ha hκ hbudget
  have he := periodDeterminant_error_le a d κ r s t
  have hlower : a * κ / 2 ≤ D := by
    have hh := (abs_le.mp he).1
    dsimp [D]
    linarith
  have hupper : D ≤ 3 * (a * κ) / 2 := by
    have hh := (abs_le.mp he).2
    dsimp [D]
    linarith
  have hnlo : a / 2 ≤ a + r := by
    have hh := (abs_le.mp hr).1
    linarith
  have hnhi : a + r ≤ 3 * a / 2 := by
    have hh := (abs_le.mp hr).2
    linarith
  have hlowmul : D ≤ (a + r) * (3 * κ) := by
    have hh := mul_le_mul_of_nonneg_right hnlo
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hκ.le)
    nlinarith [hupper, hh]
  have hhighmul : (a + r) * κ ≤ 3 * D := by
    have hh := mul_le_mul_of_nonneg_right hnhi hκ.le
    nlinarith [hlower, hh]
  unfold perturbedInversePolarization22
  constructor
  · exact (div_le_div_iff₀ (mul_pos (by norm_num) hκ) hpos).2 (by simpa using hlowmul)
  · exact (div_le_div_iff₀ hpos hκ).2 hhighmul

/-- In the actual model, the normal polarization coefficient is exactly
`1/(T/(4*pi)+c)`; a 1/T rate, not a |τ| rate. -/
theorem inversePolarization22_plumbing (c T : ℝ) :
    inversePolarization22 (schurOffset c T) =
      (schurOffset c T)⁻¹ := rfl

end ArithCoh.Jorgenson.ForwardThetaGaussian
