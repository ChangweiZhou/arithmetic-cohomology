import RequestProject.Parshin.IterationFortyOne.RationalCertificate
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Actual real exponential, logarithmic and Gamma-product consumers. Gamma
integral endpoint estimates remain explicit analytic hypotheses; numerical
certificates alone do not establish them. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationFortyOne

lemma expLower_cast (x : ℚ) (n : ℕ) :
    (expLower x n : ℝ) = ∑ k ∈ Finset.range n, (x : ℝ) ^ k / (Nat.factorial k : ℝ) := by
  simp [expLower]

lemma expLower_le_exp {x : ℚ} (hx : 0 ≤ x) (n : ℕ) :
    (expLower x n : ℝ) ≤ Real.exp (x : ℝ) := by
  rw [expLower_cast]
  exact Real.sum_le_exp_of_nonneg (by exact_mod_cast hx) n

theorem log_two_bound : Real.log 2 < 347 / 500 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).2
  have hg : (2 : ℝ) < (expLower (347 / 500) 11 : ℝ) := by
    exact_mod_cast log_gates.1
  exact hg.trans_le (by simpa using expLower_le_exp (x := 347 / 500) (by norm_num) 11)

theorem log_five_bound : Real.log 5 < 161 / 100 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).2
  have hg : (5 : ℝ) < (expLower (161 / 100) 19 : ℝ) := by
    exact_mod_cast log_gates.2.1
  exact hg.trans_le (by simpa using expLower_le_exp (x := 161 / 100) (by norm_num) 19)

theorem log_two_pi_bound : Real.log (2 * Real.pi) < 919 / 500 := by
  apply (Real.log_lt_iff_lt_exp (by positivity)).2
  have hp : Real.pi < 31416 / 10000 := by convert Real.pi_lt_d4 using 1 <;> norm_num
  have hg : 2 * (31416 / 10000 : ℝ) < (expLower (919 / 500) 15 : ℝ) := by
    have hh : ((2 * (31416 / 10000) : ℚ) : ℝ) <
        (expLower (919 / 500) 15 : ℝ) := by exact_mod_cast log_gates.2.2
    push_cast at hh
    exact hh
  have he : (expLower (919 / 500) 15 : ℝ) ≤ Real.exp (919 / 500) := by
    simpa using expLower_le_exp (x := 919 / 500) (by norm_num) 15
  linarith

/-- Actual logarithm of the given integer discriminant, normalized by degree 40. -/
theorem root_discriminant_bound :
    0 < Real.log ((2 : ℝ) ^ 72 * 5 ^ 85) / 40 ∧
    Real.log ((2 : ℝ) ^ 72 * 5 ^ 85) / 40 < 117 / 25 := by
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  constructor
  · positivity
  · have h2b := log_two_bound
    have h5b := log_five_bound
    linarith

/-- Mathlib's exponential remainder bound supplies a convenient slightly wider
upper endpoint, eliminating an extra geometric-series analytic obligation. -/
theorem height_exp_upper : Real.exp (2597 / 500) ≤
    (expUpperWide (2597 / 500) 41 : ℝ) := by
  have hc := Complex.exp_bound' (x := ((2597 / 500 : ℝ) : ℂ)) (n := 41)
    (by norm_num [Complex.norm_real, Real.norm_eq_abs])
  have hr : |Real.exp (2597 / 500) -
      ∑ k ∈ Finset.range 41, (2597 / 500 : ℝ) ^ k / (Nat.factorial k : ℝ)| ≤
      |(2597 / 500 : ℝ)| ^ 41 / (Nat.factorial 41 : ℝ) * 2 := by
    convert hc using 2 <;> norm_cast
  have hu := (abs_le.mp hr).2
  simp only [expUpperWide, Rat.cast_add, Rat.cast_mul, Rat.cast_div,
    Rat.cast_pow, Rat.cast_natCast, expLower_cast]
  norm_num only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2597 / 500)] at hu
  push_cast at hu ⊢
  linarith

/-- The Gamma product is the actual mathlib real Gamma function. -/
def gammaProduct : ℝ := Real.Gamma (1 / 5) ^ 5 * Real.Gamma (2 / 5) ^ 3 *
  Real.Gamma (3 / 5) / Real.Gamma (4 / 5)

/-- Explicit analytic boundary: integral/Taylor estimates must establish these
four endpoint inclusions. They are not axioms introduced into the environment. -/
def GammaEndpointBounds : Prop :=
  ∀ a ∈ ({1, 2, 3, 4} : Finset ℕ),
    (gammaLower a : ℝ) ≤ Real.Gamma ((a : ℝ) / 5) ∧
      Real.Gamma ((a : ℝ) / 5) ≤ (gammaUpper a : ℝ)

lemma gamma_product_lower (hG : GammaEndpointBounds) : (productLower : ℝ) ≤ gammaProduct := by
  have hL (a : ℕ) (ha : a ∈ ({1, 2, 3, 4} : Finset ℕ)) :
      (0 : ℝ) < (gammaLower a : ℝ) := by
    exact_mod_cast (gamma_endpoint_gates a ha).1
  have h1 := hG 1 (by simp)
  have h2 := hG 2 (by simp)
  have h3 := hG 3 (by simp)
  have h4 := hG 4 (by simp)
  have hl1 := hL 1 (by simp)
  have hl2 := hL 2 (by simp)
  have hl3 := hL 3 (by simp)
  have hg1 : 0 < Real.Gamma (1 / 5) := Real.Gamma_pos_of_pos (by norm_num)
  have hg2 : 0 < Real.Gamma (2 / 5) := Real.Gamma_pos_of_pos (by norm_num)
  have hg3 : 0 < Real.Gamma (3 / 5) := Real.Gamma_pos_of_pos (by norm_num)
  have hg4 : 0 < Real.Gamma (4 / 5) := Real.Gamma_pos_of_pos (by norm_num)
  norm_num only [Nat.cast_ofNat] at h1 h2 h3 h4
  unfold productLower gammaProduct
  push_cast
  apply div_le_div₀ (by positivity) _ hg4 h4.2
  gcongr
  · exact h1.1
  · exact h2.1
  · exact h3.1

/-- The exact height formula yields the claimed strict estimate once its Gamma
integral endpoint estimates have been proved. -/
theorem height_bound_from_gamma_endpoints {h : ℝ} (hG : GammaEndpointBounds)
    (hFormula : h = Real.log (4 * Real.pi) - (1 / 2) * Real.log gammaProduct) :
    h < -2597 / 1000 := by
  have hp : Real.pi < 31416 / 10000 := by convert Real.pi_lt_d4 using 1 <;> norm_num
  have hg : 16 * (31416 / 10000 : ℝ) ^ 2 *
      (expUpperWide (2597 / 500) 41 : ℝ) < (productLower : ℝ) := by
    have hh : ((16 * (31416 / 10000) ^ 2 *
        expUpperWide (2597 / 500) 41 : ℚ) : ℝ) < (productLower : ℝ) := by
      exact_mod_cast gamma_product_wide_gate
    push_cast at hh
    exact hh
  have he := height_exp_upper
  have hSquare : (4 * Real.pi) ^ 2 ≤ 16 * (31416 / 10000 : ℝ) ^ 2 := by
    nlinarith [Real.pi_pos]
  have hComparison : (4 * Real.pi) ^ 2 * Real.exp (2597 / 500) < gammaProduct := by
    have h := mul_le_mul hSquare he (Real.exp_pos _).le (by positivity)
    exact (h.trans_lt hg).trans_le (gamma_product_lower hG)
  have hLog := Real.log_lt_log (by positivity) hComparison
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _),
    Real.log_pow, Real.log_exp] at hLog
  rw [hFormula]
  linarith

end ArithCoh.Parshin.IterationFortyOne
