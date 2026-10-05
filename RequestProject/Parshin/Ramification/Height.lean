module
public import RequestProject.Parshin.Ramification.Invariants

/-! # Orbit/annulus height bound and arithmetic consequences
The actual Gram lower bound is supplied by the separate analytic construction.
This file proves its logarithmic form, maximum, collision cancellation, exact
constants, and the coefficient-two consequence without discarding the annulus
or residual ideal terms.
-/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Ramification

def P (k : ℝ) := (1+k)*(2-k)
def gain (k : ℝ) := 1+16/27*P k*max 0 (Real.log (1/(4*k)))
def arch (k : ℝ) := -1/2*Real.log 12+5/4*Real.log (P k)-Real.log (2+k)-3/2*Real.log Real.pi
def cost (k : ℝ) := 6*Real.log 2+arch k-1/2*Real.log (1-k)
def heightConstant : ℝ := 4*Real.log 2+2*Real.log 3-Real.log 5-3/2*Real.log Real.pi
def sumConstant : ℝ := 60*Real.log 2+24*Real.log 3-12*Real.log 5-6*Real.log Real.pi
def bmyConstant : ℝ := 75*Real.log 2+24*Real.log 3-12*Real.log 5-6*Real.log Real.pi

theorem P_pos {k : ℝ} (hk : 0 < k) (hh : k ≤ 1/2) : 0 < P k := by unfold P; exact mul_pos (by linarith) (by linarith)

theorem gain_ge_one {k : ℝ} (hk : 0 < k) (hh : k ≤ 1/2) : 1 ≤ gain k := by
  have hP := P_pos hk hh
  unfold gain
  have := mul_nonneg (show 0 ≤ 16/27*P k by positivity) (le_max_left (0:ℝ) (Real.log (1/(4*k))))
  linarith

theorem gain_inactive {k : ℝ} (hk : 1/4 ≤ k) : gain k = 1 := by
  have hp : 0 < k := by linarith
  have hd : 1/(4*k) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hl := Real.log_nonpos (by positivity : 0 ≤ 1/(4*k)) hd
  unfold gain
  rw [max_eq_left hl]
  ring

theorem cost_hasDerivAt {k : ℝ} (hk : 0 < k) (hh : k ≤ 1/2) :
    HasDerivAt cost (5/4/(1+k)-5/4/(2-k)-1/(2+k)+1/2/(1-k)) k := by
  have h1 := ((hasDerivAt_id k).const_add 1).log (show 1+k ≠ 0 by linarith)
  have h2 := ((hasDerivAt_id k).const_sub 2).log (show 2-k ≠ 0 by linarith)
  have h3 := ((hasDerivAt_id k).const_add 2).log (show 2+k ≠ 0 by linarith)
  have h4 := ((hasDerivAt_id k).const_sub 1).log (show 1-k ≠ 0 by linarith)
  have hP : HasDerivAt (fun x => Real.log (P x)) (1/(1+k)-1/(2-k)) k := by
    have hd := (((hasDerivAt_id k).const_add 1).mul
      ((hasDerivAt_id k).const_sub 2)).log (ne_of_gt (P_pos hk hh))
    convert hd using 1
    simp only [id_eq,Pi.mul_apply]
    field_simp [show 1+k ≠ 0 by linarith,show 2-k ≠ 0 by linarith]
    ring

  convert (((hP.const_mul (5/4)).sub_const (1/2*Real.log 12)).sub h3).sub_const
    (3/2*Real.log Real.pi) |>.const_add (6*Real.log 2) |>.sub (h4.const_mul (1/2)) using 1
  · ext x; simp [cost,arch]; ring
  · simp only [id_eq]; ring

theorem cost_derivative_fraction {k : ℝ} (hk : 0 < k) (hh : k ≤ 1/2) :
    5/4/(1+k)-5/4/(2-k)-1/(2+k)+1/2/(1-k) =
      (4*k^3+11*k^2-13*k+10)/(4*(k-2)*(k-1)*(k+1)*(k+2)) := by
  field_simp [show 1+k ≠ 0 by linarith, show 2-k ≠ 0 by linarith,
    show 2+k ≠ 0 by linarith, show 1-k ≠ 0 by linarith,
    show k-2 ≠ 0 by linarith, show k-1 ≠ 0 by linarith,
    show k+1 ≠ 0 by linarith, show k+2 ≠ 0 by linarith]
  ring

theorem cost_derivative_pos {k : ℝ} (hk : 0 < k) (hh : k ≤ 1/2) :
    0 < 5/4/(1+k)-5/4/(2-k)-1/(2+k)+1/2/(1-k) := by
  rw [cost_derivative_fraction hk hh]
  have hn : 0 < 4*k^3+11*k^2-13*k+10 := by
    have hp : 0 ≤ k^3 := by positivity
    nlinarith [sq_nonneg k]
  have hd : 0 < 4*(k-2)*(k-1)*(k+1)*(k+2) := by
    have h := mul_pos_of_neg_of_neg (show k-2 < 0 by linarith) (show k-1 < 0 by linarith)
    nlinarith [mul_pos h (show 0 < k+1 by linarith),
      mul_pos (mul_pos h (show 0 < k+1 by linarith)) (show 0 < k+2 by linarith)]
  exact div_pos hn hd

theorem cost_monotone : MonotoneOn cost (Set.Ioc 0 (1/2)) := by
  apply (strictMonoOn_of_deriv_pos (convex_Ioc 0 (1/2)) ?_ ?_).monotoneOn
  · intro k hk
    exact (cost_hasDerivAt hk.1 hk.2).continuousAt.continuousWithinAt
  · intro k hk
    have hki : k ∈ Set.Ioc (0:ℝ) (1/2) := interior_subset hk
    rw [(cost_hasDerivAt hki.1 hki.2).deriv]
    exact cost_derivative_pos hki.1 hki.2

theorem cost_endpoint : cost (1/2) = heightConstant := by
  have h12 : Real.log (12:ℝ) = 2*Real.log 2+Real.log 3 := by
    rw [show (12:ℝ) = 2^2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have h94 : Real.log (9/4:ℝ) = 2*Real.log 3-2*Real.log 2 := by
    rw [show (9/4:ℝ) = 3^2/2^2 by norm_num,Real.log_div (by norm_num) (by norm_num),Real.log_pow,Real.log_pow]; norm_num
  have h52 : Real.log (5/2:ℝ) = Real.log 5-Real.log 2 := Real.log_div (by norm_num) (by norm_num)
  have hhalf : Real.log (1/2:ℝ) = -Real.log 2 := by rw [Real.log_div (by norm_num) (by norm_num),Real.log_one]; ring
  unfold cost arch P heightConstant
  norm_num only
  rw [h12,h94,h52,hhalf]
  ring

theorem cost_uniform {k : ℝ} (hk : 0 < k) (hh : k ≤ 1/2) : cost k ≤ heightConstant := by
  rw [← cost_endpoint]
  exact cost_monotone ⟨hk,hh⟩ ⟨by norm_num,le_rfl⟩ hh

theorem improved_height {c k product D A h J : ℝ} (hc : 0 < c) (hk : 0 < k) (hh : k ≤ 1/2)
    (hp : product = c^3*k*(1-k)) (hdegree : h = D+A)
    (hfinite : D = 2*Real.log c+6*Real.log 2-1/2*Real.log product-J)
    (harch : A ≤ 1/2*Real.log k+arch k-1/2*Real.log (gain k)) :
    h ≤ 1/2*Real.log c+heightConstant-1/2*Real.log (gain k)-J := by
  have hl : Real.log product = 3*Real.log c+Real.log k+Real.log (1-k) := by
    rw [hp,Real.log_mul (by positivity) (by linarith),Real.log_mul (by positivity) (ne_of_gt hk),Real.log_pow]; norm_num
  have hC := cost_uniform hk hh
  unfold cost at hC
  rw [hl] at hfinite
  linarith

theorem improved_sum {c k h e Δ δ J : ℝ} (hN : noether 3 h e Δ δ)
    (hH : h ≤ 1/2*Real.log c+heightConstant-1/2*Real.log (gain k)-J) :
    e+Δ+δ ≤ 6*Real.log c+sumConstant-6*Real.log (gain k)-12*J := by
  unfold noether at hN
  rw [log_two_pi] at hN
  unfold heightConstant at hH
  unfold sumConstant
  linarith

theorem improved_bmy {c k h e Δ δ J : ℝ} (hN : noether 3 h e Δ δ)
    (hH : h ≤ 1/2*Real.log c+heightConstant-1/2*Real.log (gain k)-J)
    (hbudget : 2*Real.log c ≤ Δ+5*Real.log 2) :
    e ≤ 2*Δ-δ+bmyConstant-6*Real.log (gain k)-12*J := by
  have h := improved_sum hN hH
  unfold sumConstant at h
  unfold bmyConstant
  linarith

theorem improvement_constants : refinedHeightConstant-heightConstant = 5/2*Real.log 2 ∧
    refinedBMYConstant-bmyConstant = 30*Real.log 2 := by
  unfold refinedHeightConstant heightConstant refinedBMYConstant bmyConstant
  constructor <;> ring
end ArithCoh.Parshin.Ramification
