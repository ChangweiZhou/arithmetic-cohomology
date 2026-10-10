module

public import RequestProject.Mumford.MumfordFiniteOrder

/-!
# The 2-torsion defect of the squared ω²-comparison

Lemma file 1/3 for the integral issue at 2 (auditor item 3, roadmap decision C).

For the ω²-comparison, the **comparison defect** `E = I2 ⊗ (I0 ⊗ P)⁻¹` measures
the failure of exactness:
- `E = 1` is the exact comparison `I2 = I0 * P`;
- M2's squared comparison (`powered_comparison_omega_sq`) is equivalent to
  `E² = 1` (`comparisonDefect_sq_eq_one`): the defect is 2-torsion.

This is the precise content of decision C's "up to squares": the square alone
yields `E² = 1`, and nothing more.
-/

@[expose] public noncomputable section

open scoped nonZeroDivisors
open NumberField
open ArithCoh.Mumford.IntegralLinesOmegaSq
open ArithCoh.Mumford.MumfordFiniteOrder

namespace ArithCoh.Mumford.MumfordTwoTorsion

variable {K : Type*} [Field K] [NumberField K]

/-- The comparison defect `E = I2 ⊗ (I0 ⊗ P)⁻¹`, where `P = pairingLattice`.
    `E = 1` is the exact ω²-comparison; `E² = 1` is "up to squares". -/
noncomputable def comparisonDefect (I2 I0 Iω : DetLattice K) : DetLattice K :=
  I2.tensor (I0.tensor (pairingLattice I2 I0 Iω)).dual

theorem comparisonDefect_ideal (I2 I0 Iω : DetLattice K) :
    (comparisonDefect I2 I0 Iω).ideal
      = I2.ideal * (I0.ideal * (pairingLattice I2 I0 Iω).ideal)⁻¹ := rfl

/-- M2's squared comparison says exactly that the defect is 2-torsion.
    This is the precise content of decision C's "up to squares": the square
    alone yields `E² = 1`, and nothing more. -/
theorem comparisonDefect_sq_eq_one (I2 I0 Iω : DetLattice K)
    (hS : SerreLatticeData I0 Iω) :
    ((comparisonDefect I2 I0 Iω).pow 2).ideal = 1 := by
  have h := powered_comparison_omega_sq I2 I0 Iω hS
  rw [DetLattice.pow_ideal, DetLattice.pow_ideal, DetLattice.tensor_ideal] at h
  have hP : (pairingLattice I2 I0 Iω).ideal ≠ 0 :=
    (pairingLattice I2 I0 Iω).ne_zero
  rw [DetLattice.pow_ideal, comparisonDefect_ideal, mul_pow, inv_pow, h]
  exact mul_inv_cancel₀ (pow_ne_zero 2 (mul_ne_zero I0.ne_zero hP))

/-- Exactness criterion: the ω²-comparison is exact iff the defect is trivial.
    (M2's `comparison_omega_sq_exact` proves the right-to-left direction under
    Serre; here we record the equivalence as the 2-torsion analysis.) -/
theorem comparisonDefect_eq_one_iff (I2 I0 Iω : DetLattice K) :
    (comparisonDefect I2 I0 Iω).ideal = 1 ↔
      I2.ideal = (I0.tensor (pairingLattice I2 I0 Iω)).ideal := by
  have hP : (pairingLattice I2 I0 Iω).ideal ≠ 0 :=
    (pairingLattice I2 I0 Iω).ne_zero
  have hX : I0.ideal * (pairingLattice I2 I0 Iω).ideal ≠ 0 :=
    mul_ne_zero I0.ne_zero hP
  constructor
  · intro hdef1
    rw [comparisonDefect_ideal] at hdef1
    have h2 : I2.ideal = I0.ideal * (pairingLattice I2 I0 Iω).ideal := by
      have e1 : I2.ideal = I2.ideal *
          ((I0.ideal * (pairingLattice I2 I0 Iω).ideal)⁻¹ *
            (I0.ideal * (pairingLattice I2 I0 Iω).ideal)) := by
        rw [inv_mul_cancel₀ hX, mul_one]
      rw [e1, ← mul_assoc, hdef1, one_mul]
    rw [h2, DetLattice.tensor_ideal]
  · intro hexact
    rw [comparisonDefect_ideal, hexact, DetLattice.tensor_ideal]
    exact mul_inv_cancel₀ hX

end ArithCoh.Mumford.MumfordTwoTorsion
