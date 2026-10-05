module

public import RequestProject.Parshin.Multipoint
public import RequestProject.Parshin.Evaluation

/-!
# Original Frey calculation: coefficient 23

This module precedes the sharper lattice and adaptive-evaluation calculations.
The external inputs are arithmetic Noether, arithmetic degree/Smith bookkeeping,
birational duality and adjunction, and the disk/Hadamard estimate. They occur as
arguments. Neither the height bound nor the BMY bound is an input.
-/
set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin

/-- Two fibres, including the opposite points on the first fibre. -/
def freyEvaluation (t s u v : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1 / u^3, t / u^3, 1 / u^2;
     -(1 / u^3), -(t / u^3), 1 / u^2;
     1 / v^3, s / v^3, 1 / v^2]

theorem freyEvaluation_det (t s u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :
    (freyEvaluation t s u v).det = -2 * (s-t) / (u^5*v^3) := by
  simp only [freyEvaluation, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp [hu, hv]
  ring

theorem freyEvaluation_full_rank (t s u v : ℂ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hts : s ≠ t) :
    (freyEvaluation t s u v).det ≠ 0 := by
  rw [freyEvaluation_det t s u v hu hv]
  exact div_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hts))
    (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hv))

theorem same_fibre_det_zero (t : ℂ) (y : Fin 3 → ℂ) :
    (Matrix.of (fun i : Fin 3 => ![1 / y i^3, t / y i^3, 1 / y i^2])).det = 0 := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem primitive_evaluation_det (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :
    (freyEvaluation 2 3 u v).det = -2/(u^5*v^3) := by
  rw [freyEvaluation_det 2 3 u v hu hv]
  norm_num

theorem primitive_point_values (k : ℂ) :
    (2:ℂ)*(2-1)*(2-k) = 2*(2-k) ∧
    (3:ℂ)*(3-1)*(3-k) = 6*(3-k) := by constructor <;> ring

/-- The determinant of the actual change of differential basis. -/
def freyCoordinateMatrix (c b γ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![c/γ^3, 0, 0; -b*c/γ^3, c^2/γ^3, 0; 0, 0, c/γ^2]

theorem freyCoordinateMatrix_det (c b γ : ℂ) (hc : c ≠ 0) (hγ : γ ≠ 0)
    (hroot : γ^4 = c^3) : (freyCoordinateMatrix c b γ).det = 1/c^2 := by
  have h8 : γ^8 = c^6 := by
    calc γ^8 = (γ^4)^2 := by ring
         _ = (c^3)^2 := by rw [hroot]
         _ = c^6 := by ring
  simp only [freyCoordinateMatrix, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp [hc, hγ]
  rw [h8]
  ring

/-- Polynomial coordinate substitution, before dividing by the fourth root. -/
theorem frey_normalization (a b c X : ℂ) (hc : c = a+b) :
    (c*X-b)*(c*X-b-a)*(c*X) = c^2*X*(X-1)*(c*X-b) := by
  rw [hc]; ring

def primitiveArch (k : ℝ) : ℝ :=
  5/4 * Real.log (2*(2-k)) + 3/4 * Real.log (6*(3-k))
    - 2*Real.log 2 - 3/2*Real.log Real.pi

def primitiveArchConstant : ℝ :=
  5/4*Real.log 2 + 3/2*Real.log 3 - 3/2*Real.log Real.pi

def primitiveHeightConstant : ℝ :=
  29/4*Real.log 2 + 3/2*Real.log 3 - 3/2*Real.log Real.pi

def primitiveSumConstant : ℝ :=
  99*Real.log 2 + 18*Real.log 3 - 6*Real.log Real.pi

def primitiveBMYConstant : ℝ :=
  123*Real.log 2 + 18*Real.log 3 - 6*Real.log Real.pi

/-- The logarithm of the determinant absolute value. `u,v` are the positive
absolute values at an embedding, not chosen real fourth roots of the curve. -/
theorem frey_logdet {u v gap : ℝ} (hu : 0 < u) (hv : 0 < v) (hg : 0 < gap) :
    Real.log (2*gap/(u^5*v^3)) = Real.log 2 + Real.log gap
      - 5*Real.log u - 3*Real.log v := by
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by norm_num) (ne_of_gt hg),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  ring

/-- Substitution into the standard disk/Hadamard inequality for radii 1,1,2. -/
theorem primitive_arch_from_evaluation {k u v arch : ℝ}
    (hu : 0 < u) (hv : 0 < v)
    (hu4 : u^4 = 2*(2-k)) (hv4 : v^4 = 6*(3-k))
    (hHadamard : arch ≤ -Real.log (2/(u^5*v^3))
      - Real.log 2 - 3/2*Real.log Real.pi) : arch ≤ primitiveArch k := by
  have hlu : 4*Real.log u = Real.log (2*(2-k)) := by
    simpa only [Real.log_pow] using congrArg Real.log hu4
  have hlv : 4*Real.log v = Real.log (6*(3-k)) := by
    simpa only [Real.log_pow] using congrArg Real.log hv4
  have hd := frey_logdet hu hv (show (0:ℝ)<1 by norm_num)
  simp only [mul_one, Real.log_one, add_zero] at hd
  rw [hd] at hHadamard
  unfold primitiveArch
  linarith

theorem primitive_arch_uniform {k : ℝ} (hk : 0 < k) (hk1 : k < 1) :
    primitiveArch k ≤ primitiveArchConstant := by
  have h2 : Real.log (2*(2-k)) ≤ Real.log (2^2:ℝ) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have h3 : Real.log (6*(3-k)) ≤ Real.log (2*3^2:ℝ) :=
    Real.log_le_log (by linarith) (by nlinarith)
  rw [Real.log_pow] at h2
  have hl18 : Real.log (2*3^2:ℝ) = Real.log 2+2*Real.log 3 := by
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [hl18] at h3
  norm_num at h2
  unfold primitiveArch primitiveArchConstant
  linarith

/-- Adjunction contributes 4 in each of the three basis vectors. Smith/ideal
index gives `hfinite`; its residual term is nonnegative. -/
theorem primitive_finite_degree {c D J : ℝ} (hc : 0 < c) (hJ : 0 ≤ J)
    (hfinite : D + J = Real.log (2^6*c^2)) :
    D ≤ 2*Real.log c + 6*Real.log 2 := by
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at hfinite
  norm_num at hfinite
  linarith

theorem primitive_height {c k h D arch : ℝ} (hk : 0 < k) (hk1 : k < 1)
    (hdegree : h = D + arch) (hfinite : D ≤ 2*Real.log c+6*Real.log 2)
    (harch : arch ≤ primitiveArch k) :
    h ≤ 2*Real.log c + primitiveHeightConstant := by
  have := primitive_arch_uniform hk hk1
  unfold primitiveHeightConstant primitiveArchConstant at *
  linarith

theorem primitive_sum {c h e Δ δ : ℝ} (hN : noether 3 h e Δ δ)
    (hH : h ≤ 2*Real.log c + primitiveHeightConstant) :
    e+Δ+δ ≤ 24*Real.log c + primitiveSumConstant := by
  unfold noether at hN
  rw [log_two_pi] at hN
  unfold primitiveHeightConstant at hH
  unfold primitiveSumConstant
  linarith

/-- Both parity cases give the elementary odd-part estimate. `N` is the odd
part; its divisibility bounds are inputs of ordinary integer factorization. -/
theorem odd_part_size {a b c N : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : c = a+b) (hodd : c ≤ N ∨ a*b ≤ N) : c ≤ 2*N := by
  rcases hodd with h | h
  · linarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem odd_discriminant_log {c N Δ : ℝ} (hc : 0 < c) (hN : 0 < N)
    (hsize : c ≤ 2*N) (hlocal : Real.log N ≤ Δ) :
    Real.log c ≤ Δ + Real.log 2 := by
  have h := Real.log_le_log hc hsize
  rw [Real.log_mul (by norm_num) (ne_of_gt hN)] at h
  linarith

/-- Original coefficient 23, proved before either refinement. -/
theorem primitive_bmy {c h e Δ δ : ℝ} (hN : noether 3 h e Δ δ)
    (hH : h ≤ 2*Real.log c + primitiveHeightConstant)
    (hodd : Real.log c ≤ Δ + Real.log 2) :
    e ≤ 23*Δ-δ+primitiveBMYConstant := by
  have := primitive_sum hN hH
  unfold primitiveSumConstant at *
  unfold primitiveBMYConstant
  linarith

theorem primitive_bmy_absolute {c h e Δ δ δabs : ℝ} (hN : noether 3 h e Δ δ)
    (hH : h ≤ 2*Real.log c + primitiveHeightConstant)
    (hodd : Real.log c ≤ Δ + Real.log 2) (hδ : -δ ≤ δabs) :
    e ≤ 23*Δ+δabs+primitiveBMYConstant := by
  have := primitive_bmy hN hH hodd
  linarith
end ArithCoh.Parshin
