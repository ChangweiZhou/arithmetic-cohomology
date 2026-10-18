module
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.TangentSeparation

/-- The actual Hilbert-space adjoint square has the same kernel as its operator.
Constructing the curve's canonical multiplication operator is a separate obligation. -/
theorem adjoint_square_kernel {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (T : E →L[ℂ] F) (q : E) :
    (ContinuousLinearMap.adjoint T) (T q) = 0 ↔ T q = 0 := by
  constructor
  · intro h
    have hh := ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left T q
    simp only [ContinuousLinearMap.comp_apply, h, inner_zero_left, map_zero] at hh
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (T q)])
  · intro h
    simp [h]

/-- The leading quadratic response follows exactly from Tq=t sigma.
This does not assert an eigenvalue expansion or construct the family. -/
theorem exact_quadratic_response {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : E →L[ℂ] F) (q : E) (sigma : F) (t : ℂ)
    (h : T q = t • sigma) : ‖T q‖^2 = ‖t‖^2 * ‖sigma‖^2 := by
  rw [h, norm_smul, mul_pow]

/-- Invariant and anti-invariant vectors are orthogonal under an isometry.
The central hyperelliptic action and its metric invariance must be instantiated. -/
theorem invariant_anti_invariant_orthogonal {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →ₗ[ℂ] E) (sigma x : E)
    (hinner : inner ℂ (A sigma) (A x) = inner ℂ sigma x)
    (hanti : A sigma = -sigma) (hinv : A x = x) :
    inner ℂ sigma x = 0 := by
  rw [hanti, hinv, inner_neg_left] at hinner
  linear_combination -(1/2:ℂ)*hinner

theorem response_coefficient_positive {E : Type*} [NormedAddCommGroup E]
    (sigma : E) (h : sigma ≠ 0) : 0 < ‖sigma‖^2 := by
  exact sq_pos_of_pos (norm_pos_iff.mpr h)

end ArithCoh.Parshin.TangentSeparation
