import RequestProject.Parshin.PrymBoundaryAnalytic.UniformAnalyticBounds
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Filter Topology
namespace ArithCoh.Parshin.PrymSeparating

/-- Coefficients of u^k on uv=t, obtained from the actual coefficient array.
The analogous v-coefficients use the transposed array. -/
def diagonalSeries (c : ℕ → ℕ → ℂ) (k : ℕ) (t : ℂ) : ℂ :=
  ∑' n, c (n+k) n*t^n

theorem diagonal_term_bound (c : ℕ → ℕ → ℂ) (M q : ℝ)
    (hc : ∀ m n, ‖c m n‖ ≤ M*q^(m+n)) (k n : ℕ) (t : ℂ) :
    ‖c (n+k) n*t^n‖ ≤ (M*q^k)*(q^2*‖t‖)^n := by
  rw [norm_mul,norm_pow]
  calc
    _ ≤ (M*q^(n+k+n))*‖t‖^n := mul_le_mul_of_nonneg_right (hc (n+k) n) (pow_nonneg (norm_nonneg _) _)
    _ = _ := by simp [pow_add,mul_pow]; ring

theorem diagonal_series_summable (c : ℕ → ℕ → ℂ) (M q : ℝ)
    (hc : ∀ m n, ‖c m n‖ ≤ M*q^(m+n)) (k : ℕ) (t : ℂ)
    (ht : q^2*‖t‖ < 1) : Summable (fun n => ‖c (n+k) n*t^n‖) := by
  exact PrymBoundaryAnalytic.summable_norm_of_geometric_bound _ (M*q^k)
    (q^2*‖t‖) (by positivity) ht (diagonal_term_bound c M q hc k · t)

/-- Common Cauchy coefficient bounds yield a geometric majorant for the
regrouped modes. This does not assume a final normalized Gram limit. -/
theorem diagonal_series_norm_bound (c : ℕ → ℕ → ℂ) (M q : ℝ)
    (hM : 0 ≤ M) (hq : 0 ≤ q)
    (hc : ∀ m n, ‖c m n‖ ≤ M*q^(m+n)) (k : ℕ) (t : ℂ)
    (ht : q^2*‖t‖ ≤ 1/2) : ‖diagonalSeries c k t‖ ≤ 2*M*q^k := by
  have hθ : 0 ≤ q^2*‖t‖ := by positivity
  have hθ₁ : q^2*‖t‖ < 1 := by linarith
  have hsum := diagonal_series_summable c M q hc k t hθ₁
  have hb := (summable_geometric_of_lt_one hθ hθ₁).mul_left (M*q^k)
  calc
    _ ≤ ∑' n, ‖c (n+k) n*t^n‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n, (M*q^k)*(q^2*‖t‖)^n :=
      hsum.tsum_le_tsum (fun n => diagonal_term_bound c M q hc k n t) hb
    _ = (M*q^k)/(1-q^2*‖t‖) := by rw [tsum_mul_left,tsum_geometric_of_lt_one hθ hθ₁]; rfl
    _ ≤ 2*M*q^k := (div_le_iff₀ (by linarith : 0 < 1-q^2*‖t‖)).mpr (by
      have hp : 0 ≤ M*q^k := by positivity
      nlinarith)

/-- Both ends of the collar inherit uniform mode decay from one coefficient
array. q is the inverse bidisk radius and ε is the collar cutoff. -/
theorem diagonal_cutoff_geometric (c : ℕ → ℕ → ℂ) (M q ε : ℝ)
    (hM : 0 ≤ M) (hq : 0 ≤ q) (hε : 0 ≤ ε)
    (hc : ∀ m n, ‖c m n‖ ≤ M*q^(m+n)) (t : ℂ)
    (ht : q^2*‖t‖ ≤ 1/2) (k : ℕ) :
    ‖diagonalSeries c k t‖*ε^k ≤ 2*M*(q*ε)^k := by
  calc
    _ ≤ (2*M*q^k)*ε^k := mul_le_mul_of_nonneg_right
      (diagonal_series_norm_bound c M q hM hq hc k t ht) (pow_nonneg hε _)
    _ = _ := by rw [mul_pow]; ring

/-- Coefficientwise limits of the regrouped diagonal series are obtained
from the raw double coefficient array, via one fixed summable majorant. -/
theorem diagonal_series_tendsto {X : Type*} {l : Filter X}
    (c : ℕ → ℕ → ℂ) (M q : ℝ) (hM : 0 ≤ M) (hq : 0 ≤ q)
    (hc : ∀ m n, ‖c m n‖ ≤ M*q^(m+n)) (k : ℕ)
    (t : X → ℂ) (ht : Tendsto t l (𝓝 0)) :
    Tendsto (fun x => diagonalSeries c k (t x)) l (𝓝 (c k 0)) := by
  have hθ : Tendsto (fun x => q^2*‖t x‖) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=q^2)).mul ht.norm
  have hbound : ∀ᶠ x in l, ∀ n,
      ‖c (n+k) n*(t x)^n‖ ≤ (M*q^k)*(1/2:ℝ)^n := by
    filter_upwards [hθ.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2))] with x hx n
    apply (diagonal_term_bound c M q hc k n (t x)).trans
    gcongr
  have hs : Summable (fun n : ℕ => (M*q^k)*(1/2:ℝ)^n) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)).mul_left _
  have h := tendsto_tsum_of_dominated_convergence hs
    (fun n => (tendsto_const_nhds (x:=c (n+k) n)).mul (ht.pow n)) hbound
  have hzero : (∑' n : ℕ, c (n+k) n*(0:ℂ)^n)=c k 0 := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [zero_pow hn]
  simpa only [diagonalSeries,hzero] using h

end ArithCoh.Parshin.PrymSeparating
