module
public import RequestProject.Parshin.FreyPrimitive
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Adaptive evaluation and the uniform maximum

The logarithmic maximum is proved by differentiation on (0,1/2]. The novel
adaptive bound is derived from the standard Hadamard estimate, not assumed.
-/
set_option autoImplicit false

@[expose] public section
noncomputable section
namespace ArithCoh.Parshin

theorem adaptive_evaluation_det (k u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :
    (freyEvaluation (-k) 2 u v).det = -2*(2+k)/(u^5*v^3) := by
  rw [freyEvaluation_det (-k) 2 u v hu hv]
  congr 2
  ring

theorem adaptive_point_values (k : ℂ) :
    (-k)*(-k-1)*(-k-k) = -2*k^2*(1+k) ∧
    (2:ℂ)*(2-1)*(2-k) = 2*(2-k) := by constructor <;> ring

def adaptiveArch (k : ℝ) : ℝ :=
  Real.log 2 + 5/4*Real.log (1+k) + 3/4*Real.log (2-k)
    - Real.log (2+k) - 3/2*Real.log Real.pi

def adaptiveQ (k : ℝ) : ℝ := adaptiveArch k - 1/2*Real.log (1-k)

def refinedHeightConstant : ℝ :=
  13/2*Real.log 2 + 2*Real.log 3 - Real.log 5 - 3/2*Real.log Real.pi

def refinedSumConstant : ℝ :=
  90*Real.log 2 + 24*Real.log 3 - 12*Real.log 5 - 6*Real.log Real.pi

def intermediateBMYConstant : ℝ :=
  96*Real.log 2 + 24*Real.log 3 - 12*Real.log 5 - 6*Real.log Real.pi

def refinedBMYConstant : ℝ :=
  105*Real.log 2 + 24*Real.log 3 - 12*Real.log 5 - 6*Real.log Real.pi

/-- Exact derivative, including all four moving logarithms. -/
theorem adaptiveQ_hasDerivAt {k : ℝ} (hk : 0 < k) (hk1 : k < 1) :
    HasDerivAt adaptiveQ
      (5/4/(1+k)-3/4/(2-k)-1/(2+k)+1/2/(1-k)) k := by
  have h1 := ((hasDerivAt_id k).const_add 1).log (show 1+k ≠ 0 by linarith)
  have h2 := ((hasDerivAt_id k).const_sub 2).log (show 2-k ≠ 0 by linarith)
  have h3 := ((hasDerivAt_id k).const_add 2).log (show 2+k ≠ 0 by linarith)
  have h4 := ((hasDerivAt_id k).const_sub 1).log (show 1-k ≠ 0 by linarith)
  convert (((h1.const_mul (5/4)).add_const (Real.log 2)).add
    (h2.const_mul (3/4))).sub h3 |>.sub_const (3/2*Real.log Real.pi)
    |>.sub (h4.const_mul (1/2)) using 1
  · ext x; simp only [adaptiveQ, adaptiveArch, id_eq, Pi.add_apply, Pi.sub_apply]; ring
  · simp only [id_eq]; ring

theorem adaptiveQ_derivative_fraction {k : ℝ} (hk : 0 < k) (hk1 : k < 1) :
    5/4/(1+k)-3/4/(2-k)-1/(2+k)+1/2/(1-k) =
      (2*k^3+7*k^2-11*k+14)/(4*(k-2)*(k-1)*(k+1)*(k+2)) := by
  field_simp [show 1+k ≠ 0 by linarith, show 2-k ≠ 0 by linarith,
    show 2+k ≠ 0 by linarith, show 1-k ≠ 0 by linarith,
    show k-2 ≠ 0 by linarith, show k-1 ≠ 0 by linarith,
    show k+1 ≠ 0 by linarith, show k+2 ≠ 0 by linarith]
  ring

/-- Positivity on the whole relevant interval, without numerical sampling. -/
theorem adaptiveQ_derivative_pos {k : ℝ} (hk : 0 < k) (hkhalf : k ≤ 1/2) :
    0 < 5/4/(1+k)-3/4/(2-k)-1/(2+k)+1/2/(1-k) := by
  rw [adaptiveQ_derivative_fraction hk (by linarith)]
  have hnum : 0 < 2*k^3+7*k^2-11*k+14 := by
    have : 0 ≤ k^3 := by positivity
    nlinarith [sq_nonneg k]
  have hden : 0 < 4*(k-2)*(k-1)*(k+1)*(k+2) := by
    have hn : 0 < (k-2)*(k-1) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    nlinarith [mul_pos hn (show 0 < k+1 by linarith),
      mul_pos (mul_pos hn (show 0 < k+1 by linarith)) (show 0 < k+2 by linarith)]
  exact div_pos hnum hden

theorem adaptiveQ_monotone : MonotoneOn adaptiveQ (Set.Ioc 0 (1/2)) := by
  apply (strictMonoOn_of_deriv_pos (convex_Ioc 0 (1/2)) ?_ ?_).monotoneOn
  · intro k hk
    exact (adaptiveQ_hasDerivAt hk.1 (by linarith [hk.2])).continuousAt.continuousWithinAt
  · intro k hk
    have hki : k ∈ Set.Ioc (0:ℝ) (1/2) := interior_subset hk
    rw [(adaptiveQ_hasDerivAt hki.1 (by linarith [hki.2])).deriv]
    exact adaptiveQ_derivative_pos hki.1 hki.2

/-- Exact endpoint constant; decimal approximations are not used. -/
theorem adaptiveQ_endpoint : 6*Real.log 2 + adaptiveQ (1/2) = refinedHeightConstant := by
  have h32 : Real.log (3/2:ℝ) = Real.log 3-Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
  have h52 : Real.log (5/2:ℝ) = Real.log 5-Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
  have h12 : Real.log (1/2:ℝ) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]; ring
  unfold adaptiveQ adaptiveArch refinedHeightConstant
  norm_num only at *
  rw [h32, h52, h12]
  ring

theorem adaptiveQ_uniform {k : ℝ} (hk : 0 < k) (hkhalf : k ≤ 1/2) :
    6*Real.log 2 + adaptiveQ k ≤ refinedHeightConstant := by
  rw [← adaptiveQ_endpoint]
  have := adaptiveQ_monotone ⟨hk, hkhalf⟩ ⟨by norm_num, le_rfl⟩ hkhalf
  linarith

/-- Substitution of the root norms and radii k,k,1 into Hadamard. -/
theorem adaptive_arch_from_evaluation {k u v arch : ℝ}
    (hk : 0 < k) (hk1 : k < 1) (hu : 0 < u) (hv : 0 < v)
    (hu4 : u^4 = 2*k^2*(1+k)) (hv4 : v^4 = 2*(2-k))
    (hHadamard : arch ≤ -Real.log (2*(2+k)/(u^5*v^3))
      - 2*Real.log k - 3/2*Real.log Real.pi) :
    arch ≤ 1/2*Real.log k + adaptiveArch k := by
  have hlu : 4*Real.log u = Real.log 2+2*Real.log k+Real.log (1+k) := by
    have h := congrArg Real.log hu4
    rw [Real.log_pow, Real.log_mul (by positivity) (by linarith),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
    norm_num at h
    exact h
  have hlv : 4*Real.log v = Real.log 2+Real.log (2-k) := by
    have h := congrArg Real.log hv4
    rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)] at h
    norm_num at h
    exact h
  rw [frey_logdet hu hv (by linarith)] at hHadamard
  unfold adaptiveArch
  linarith

/-- All-prime lattice saving, from the determinant coordinate and ideal norm. -/
theorem refined_finite_degree {c product D J : ℝ}
    (hc : 0 < c) (hJ : 0 ≤ J)
    (hfinite : D+J = Real.log (2^6*c^2)-1/2*Real.log product) :
    D ≤ 2*Real.log c+6*Real.log 2-1/2*Real.log product := by
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at hfinite
  norm_num at hfinite
  linarith

/-- Cancellation of the colliding-branch term against the lattice determinant. -/
theorem refined_height {c k product h D arch : ℝ}
    (hc : 0 < c) (hk : 0 < k) (hkhalf : k ≤ 1/2)
    (hp : product = c^3*k*(1-k)) (hdegree : h = D+arch)
    (hfinite : D ≤ 2*Real.log c+6*Real.log 2-1/2*Real.log product)
    (harch : arch ≤ 1/2*Real.log k+adaptiveArch k) :
    h ≤ 1/2*Real.log c+refinedHeightConstant := by
  have hl : Real.log product = 3*Real.log c+Real.log k+Real.log (1-k) := by
    rw [hp, Real.log_mul (by positivity) (by linarith),
      Real.log_mul (by positivity) (ne_of_gt hk), Real.log_pow]
    norm_num
  have hQ := adaptiveQ_uniform hk hkhalf
  unfold adaptiveQ at hQ
  rw [hl] at hfinite
  linarith

theorem refined_sum {c h e Δ δ : ℝ} (hN : noether 3 h e Δ δ)
    (hH : h ≤ 1/2*Real.log c+refinedHeightConstant) :
    e+Δ+δ ≤ 6*Real.log c+refinedSumConstant := by
  unfold noether at hN
  rw [log_two_pi] at hN
  unfold refinedHeightConstant at hH
  unfold refinedSumConstant
  linarith

/-- First refinement: coefficient 5, using only the earlier odd-prime budget. -/
theorem intermediate_bmy {c h e Δ δ : ℝ} (hN : noether 3 h e Δ δ)
    (hH : h ≤ 1/2*Real.log c+refinedHeightConstant)
    (hodd : Real.log c ≤ Δ+Real.log 2) :
    e ≤ 5*Δ-δ+intermediateBMYConstant := by
  have := refined_sum hN hH
  unfold refinedSumConstant at *
  unfold intermediateBMYConstant
  linarith
end ArithCoh.Parshin
