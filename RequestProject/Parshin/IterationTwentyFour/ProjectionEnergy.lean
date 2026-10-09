import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-! The actual Gram inverse produces a symmetric projection. Its response
matrix is an edge Laplacian, with exact quadratic energy. No analytic Hessian
identification or integral-cycle/matrix-tree theorem is assumed implicitly. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix
namespace ArithCoh.Parshin.IterationTwentyFour
variable {E R : Type*} [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R]

def gramProjection (A : Matrix R E ℝ) : Matrix E E ℝ :=
  Aᵀ * (A * Aᵀ)⁻¹ * A

theorem gramProjection_symmetric (A : Matrix R E ℝ) :
    (gramProjection A)ᵀ = gramProjection A := by
  simp [gramProjection, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
    Matrix.mul_assoc]

theorem gramProjection_idempotent (A : Matrix R E ℝ)
    (h : IsUnit (A * Aᵀ).det) : gramProjection A * gramProjection A = gramProjection A := by
  unfold gramProjection
  calc
    (Aᵀ * (A * Aᵀ)⁻¹ * A) * (Aᵀ * (A * Aᵀ)⁻¹ * A) =
        Aᵀ * ((A * Aᵀ)⁻¹ * (A * Aᵀ)) * (A * Aᵀ)⁻¹ * A := by
          simp only [Matrix.mul_assoc]
    _ = Aᵀ * (A * Aᵀ)⁻¹ * A := by rw [Matrix.nonsing_inv_mul _ h]; simp

theorem gramProjection_trace (A : Matrix R E ℝ)
    (h : IsUnit (A * Aᵀ).det) :
    Matrix.trace (gramProjection A) = (Fintype.card R : ℝ) := by
  unfold gramProjection
  rw [Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ h]
  simp

def response (P : Matrix E E ℝ) (e f : E) : ℝ :=
  (if e=f then P e e else 0) - (P e f)^2

theorem projection_row_squares {P : Matrix E E ℝ} (hs : Pᵀ=P) (hi : P*P=P) (e : E) :
    ∑ f, (P e f)^2 = P e e := by
  have h := congrArg (fun M : Matrix E E ℝ => M e e) hi
  simp only [Matrix.mul_apply] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro f _
  have hf := congrArg (fun M : Matrix E E ℝ => M e f) hs
  simp only [Matrix.transpose_apply] at hf
  rw [hf]; ring

theorem projection_diagonal_bounds {P : Matrix E E ℝ} (hs : Pᵀ=P) (hi : P*P=P) (e : E) :
    0 ≤ P e e ∧ P e e ≤ 1 := by
  have hrow := projection_row_squares hs hi e
  have hnon : 0 ≤ ∑ f, (P e f)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hdiag : (P e e)^2 ≤ ∑ f, (P e f)^2 :=
    Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ e)
  constructor <;> nlinarith

theorem response_offdiag {P : Matrix E E ℝ} {e f : E} (h : e ≠ f) :
    response P e f ≤ 0 := by simp [response,h,sq_nonneg]

theorem response_row_sum {P : Matrix E E ℝ} (hs : Pᵀ=P) (hi : P*P=P) (e : E) :
    ∑ f, response P e f = 0 := by
  simp only [response, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, projection_row_squares hs hi, sub_self]

/-- Double-sum version of the edge energy avoids choosing an ordering of edges.
The factor 1/2 counts each unordered pair once. -/
theorem response_energy {P : Matrix E E ℝ} (hs : Pᵀ=P) (hi : P*P=P) (z : E → ℝ) :
    ∑ e, ∑ f, z e * response P e f * z f =
      (1/2:ℝ) * ∑ e, ∑ f, (P e f)^2 * (z e-z f)^2 := by
  have hswap : (∑ e, ∑ f, (P e f)^2 * (z f)^2) =
      ∑ e, ∑ f, (P e f)^2 * (z e)^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro e _
    apply Finset.sum_congr rfl; intro f _
    have hf := congrArg (fun M : Matrix E E ℝ => M e f) hs
    simp only [Matrix.transpose_apply] at hf
    rw [hf]
  have hrows : (∑ e, ∑ f, (P e f)^2 * (z e)^2) = ∑ e, P e e * (z e)^2 := by
    apply Finset.sum_congr rfl; intro e _
    rw [← Finset.sum_mul, projection_row_squares hs hi]
  have hexpand : (∑ e, ∑ f, (P e f)^2 * (z e-z f)^2) =
      (∑ e, ∑ f, (P e f)^2 * (z e)^2) +
      (∑ e, ∑ f, (P e f)^2 * (z f)^2) -
      2 * (∑ e, ∑ f, z e * (P e f)^2 * z f) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro e _
    apply Finset.sum_congr rfl; intro f _; ring
  have hleft : (∑ e, ∑ f, z e * response P e f * z f) =
      (∑ e, P e e * (z e)^2) - ∑ e, ∑ f, z e * (P e f)^2 * z f := by
    simp only [response, mul_sub, sub_mul, Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro e _
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    ring
  rw [hexpand, hswap, hrows, hleft]
  ring

theorem response_energy_nonneg {P : Matrix E E ℝ} (hs : Pᵀ=P) (hi : P*P=P) (z : E → ℝ) :
    0 ≤ ∑ e, ∑ f, z e * response P e f * z f := by
  rw [response_energy hs hi]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun e _ =>
    Finset.sum_nonneg (fun f _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))))

end ArithCoh.Parshin.IterationTwentyFour
