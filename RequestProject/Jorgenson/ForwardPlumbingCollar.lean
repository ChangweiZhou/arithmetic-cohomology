module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Jorgenson forward: logarithmic differential on the actual plumbing collar

The source family is locally the smooth affine curve z*w = tau, with
transition w = tau/z for tau != 0.  The local meromorphic form dz/z
changes to -dw/w. This gives the opposite residues on the two branches
of the nodal normalization. This is an actual local geometric producer,
not a hypothetical period matrix or assumed Fay asymptotic.

These are source-level proof drafts: this environment has no Lean compiler.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardPlumbing

/-- Transition function between the two plumbing charts `z*w=tau`. -/
def collarSwap (tau z : ℂ) : ℂ := tau / z

/-- The plumbing equation is satisfied on each nonzero coordinate chart. -/
theorem collarSwap_equation (tau z : ℂ) (hz : z ≠ 0) :
    z * collarSwap tau z = tau := by
  unfold collarSwap
  field_simp [hz]

/-- At nonzero smoothing parameter the two coordinate charts are inverses. -/
theorem collarSwap_involutive (tau z : ℂ)
    (htau : tau ≠ 0) (hz : z ≠ 0) :
    collarSwap tau (collarSwap tau z) = z := by
  unfold collarSwap
  field_simp [htau, hz]
  <;> ring

/-- Nonvanishing of the complementary coordinate on a smooth fibre. -/
theorem collarSwap_ne_zero (tau z : ℂ)
    (htau : tau ≠ 0) (hz : z ≠ 0) :
    collarSwap tau z ≠ 0 := by
  unfold collarSwap
  exact div_ne_zero htau hz

/-- Literal holomorphic derivative of the plumbing transition. -/
theorem collarSwap_hasDerivAt (tau z : ℂ) (hz : z ≠ 0) :
    HasDerivAt (collarSwap tau) (-tau / z ^ 2) z := by
  have h := (hasDerivAt_inv hz).const_mul tau
  convert h using 1 <;> simp [collarSwap, div_eq_mul_inv] <;> ring

/-- Exact coordinate transition for the logarithmic one-form:
    (dw/dz)/w = -1/z. The minus sign is the opposite residue. -/
theorem collarSwap_logarithmic_derivative (tau z : ℂ)
    (htau : tau ≠ 0) (hz : z ≠ 0) :
    (-tau / z ^ 2) / collarSwap tau z = -1 / z := by
  unfold collarSwap
  field_simp [htau, hz]
  <;> ring

/-- For any Laurent residue c, the normalized local forms glue with
    opposite signs across the plumbing collar. -/
theorem collar_logarithmic_form_transition (tau z residue : ℂ)
    (htau : tau ≠ 0) (hz : z ≠ 0) :
    (residue / collarSwap tau z) * (-tau / z ^ 2) =
      -(residue / z) := by
  unfold collarSwap
  field_simp [htau, hz]
  <;> ring

/-- The universal A-normalization scalar is nonzero. -/
theorem periodNormalization_ne_zero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
    Complex.I_ne_zero

end ArithCoh.Jorgenson.ForwardPlumbing
