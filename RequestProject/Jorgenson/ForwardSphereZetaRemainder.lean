module

public import RequestProject.Jorgenson.ForwardSphereZetaElementaryBounds
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Tactic.FunProp

/-!
# The absolutely convergent remainder of the round-sphere zeta

For the actual mode index l = n+1 (n : ℕ) put
  a = log l,  b = log(l+1),
  A_l(s) = (e^{-2sa} + e^{-2sb})/2,
and define the remainder term

  g_l(s) = (2l+1) (e^{-s(a+b)} - A_l(s) + (s²/2) A_l(s+1)).

Here (2l+1)e^{-s(a+b)} is exactly the sphere mode (2l+1)(l(l+1))^{-s}.
Writing L = b-a and q = e^{-(a+b)} = 1/(l(l+1)) gives the exact identity

  g_l(s) = (2l+1) e^{-s(a+b)}
    (-(E₁/2) + (s²/2)(q-L²) + (s²q/4)E₂),

with E₁, E₂ the even exponential Taylor remainders. Together with the
elementary inequalities this proves, for Re s ≥ -1/2,

  ‖g_l(s)‖ ≤ 6 ‖s‖² K(‖s‖) / l².

Consequently the remainder G(s) = ∑ g_l(s) is holomorphic on
Re s > -1/2 and satisfies ‖G(s)‖ ≤ C ‖s‖² near zero, hence
G(0) = 0 and G'(0) = 0.
-/

@[expose] public noncomputable section

open Complex Filter Topology Asymptotics

namespace ArithCoh.Jorgenson.ForwardSphere

/-- log l for the actual mode l = n+1. -/
def sphereLogLower (n : ℕ) : ℝ := Real.log ((n : ℝ) + 1)

/-- log (l+1) for the actual mode l = n+1. -/
def sphereLogUpper (n : ℕ) : ℝ := Real.log ((n : ℝ) + 2)

/-- The actual sphere mode (2l+1)(l(l+1))^{-s}, l = n+1. -/
def sphereModeTerm (s : ℂ) (n : ℕ) : ℂ :=
  (2 * (n : ℂ) + 3) *
    Complex.exp (-s * ((sphereLogLower n : ℂ) + (sphereLogUpper n : ℂ)))

/-- Average of the two neighbouring pure powers l^{-2s}, (l+1)^{-2s}. -/
def sphereNeighbourAverage (s : ℂ) (n : ℕ) : ℂ :=
  (Complex.exp (-2 * s * (sphereLogLower n : ℂ)) +
    Complex.exp (-2 * s * (sphereLogUpper n : ℂ))) / 2

/-- The remainder term g_l(s). -/
def sphereRemainderTerm (s : ℂ) (n : ℕ) : ℂ :=
  (2 * (n : ℂ) + 3) *
    (Complex.exp (-s * ((sphereLogLower n : ℂ) + (sphereLogUpper n : ℂ))) -
      sphereNeighbourAverage s n +
      s ^ 2 / 2 * sphereNeighbourAverage (s + 1) n)

/-- The remainder G(s) = ∑ g_l(s). -/
def sphereRemainder (s : ℂ) : ℂ :=
  ∑' n : ℕ, sphereRemainderTerm s n

/-- The growth constant K(r) = r² e^r + 4 + (r+1)² e^{r+1}/2. -/
def sphereRemainderConstant (r : ℝ) : ℝ :=
  r ^ 2 * Real.exp r + 4 + (r + 1) ^ 2 * Real.exp (r + 1) / 2

theorem sphereRemainderConstant_nonneg {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ sphereRemainderConstant r := by
  unfold sphereRemainderConstant
  positivity

theorem sphereRemainderConstant_mono {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    sphereRemainderConstant r ≤ sphereRemainderConstant R := by
  unfold sphereRemainderConstant
  have h1 : Real.exp r ≤ Real.exp R := Real.exp_le_exp.mpr hrR
  have h2 : Real.exp (r + 1) ≤ Real.exp (R + 1) := Real.exp_le_exp.mpr (by linarith)
  gcongr

/-- Exact Taylor-remainder form of g_l(s). -/
theorem sphereRemainderTerm_eq (s : ℂ) (n : ℕ) :
    sphereRemainderTerm s n =
      (2 * (n : ℂ) + 3) *
        Complex.exp (-s * ((sphereLogLower n : ℂ) + (sphereLogUpper n : ℂ))) *
        (-(Complex.exp (s * ((sphereLogUpper n : ℂ) - sphereLogLower n)) +
              Complex.exp (-(s * ((sphereLogUpper n : ℂ) - sphereLogLower n))) - 2 -
              (s * ((sphereLogUpper n : ℂ) - sphereLogLower n)) ^ 2) / 2 +
          s ^ 2 / 2 *
            (Complex.exp (-((sphereLogLower n : ℂ) + sphereLogUpper n)) -
              ((sphereLogUpper n : ℂ) - sphereLogLower n) ^ 2) +
          s ^ 2 * Complex.exp (-((sphereLogLower n : ℂ) + sphereLogUpper n)) / 4 *
            (Complex.exp ((s + 1) * ((sphereLogUpper n : ℂ) - sphereLogLower n)) +
              Complex.exp (-((s + 1) * ((sphereLogUpper n : ℂ) - sphereLogLower n))) -
              2)) := by
  set a : ℂ := (sphereLogLower n : ℂ)
  set b : ℂ := (sphereLogUpper n : ℂ)
  have e1 : Complex.exp (-2 * s * a) =
      Complex.exp (-s * (a + b)) * Complex.exp (s * (b - a)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e2 : Complex.exp (-2 * s * b) =
      Complex.exp (-s * (a + b)) * Complex.exp (-(s * (b - a))) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e3 : Complex.exp (-2 * (s + 1) * a) =
      Complex.exp (-s * (a + b)) * Complex.exp (-(a + b)) *
        Complex.exp ((s + 1) * (b - a)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have e4 : Complex.exp (-2 * (s + 1) * b) =
      Complex.exp (-s * (a + b)) * Complex.exp (-(a + b)) *
        Complex.exp (-((s + 1) * (b - a))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  unfold sphereRemainderTerm sphereNeighbourAverage
  rw [e1, e2, e3, e4]
  ring

/-- x = 1/(n+1) for the actual mode. -/
theorem sphere_gap_eq (n : ℕ) :
    sphereLogUpper n - sphereLogLower n =
      Real.log (1 + 1 / ((n : ℝ) + 1)) := by
  unfold sphereLogUpper sphereLogLower
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [← Real.log_div (by positivity) h1.ne']
  congr 1
  field_simp
  ring

theorem sphere_product_eq (n : ℕ) :
    Real.exp (-(sphereLogLower n + sphereLogUpper n)) =
      (1 / ((n : ℝ) + 1)) ^ 2 / (1 + 1 / ((n : ℝ) + 1)) := by
  unfold sphereLogUpper sphereLogLower
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  rw [Real.exp_neg, Real.exp_add, Real.exp_log h1, Real.exp_log h2]
  field_simp
  ring

/-- Bound on the spectral factor |e^{-s(a+b)}| ≤ l+1 for Re s ≥ -1/2. -/
theorem sphere_mode_exp_norm_le (s : ℂ) (hs : -1 / 2 ≤ s.re) (n : ℕ) :
    ‖Complex.exp (-s * ((sphereLogLower n : ℂ) + (sphereLogUpper n : ℂ)))‖ ≤
      (n : ℝ) + 2 := by
  rw [Complex.norm_exp]
  have hab : 0 ≤ sphereLogLower n + sphereLogUpper n := by
    unfold sphereLogLower sphereLogUpper
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h2 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have := Real.log_nonneg h1
    have := Real.log_nonneg h2
    linarith
  have hre : (-s * ((sphereLogLower n : ℂ) + (sphereLogUpper n : ℂ))).re =
      -s.re * (sphereLogLower n + sphereLogUpper n) := by
    simp [Complex.mul_re]
  rw [hre]
  have hle : -s.re * (sphereLogLower n + sphereLogUpper n) ≤
      (sphereLogLower n + sphereLogUpper n) / 2 := by nlinarith
  have hsq : Real.exp ((sphereLogLower n + sphereLogUpper n) / 2) ^ 2 ≤
      ((n : ℝ) + 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    push_cast
    rw [show (2 : ℝ) * ((sphereLogLower n + sphereLogUpper n) / 2) =
      sphereLogLower n + sphereLogUpper n by ring]
    unfold sphereLogLower sphereLogUpper
    rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hpos : 0 ≤ (n : ℝ) + 2 := by positivity
  calc Real.exp (-s.re * (sphereLogLower n + sphereLogUpper n))
      ≤ Real.exp ((sphereLogLower n + sphereLogUpper n) / 2) := Real.exp_le_exp.mpr hle
    _ ≤ (n : ℝ) + 2 := by
      nlinarith [Real.exp_pos ((sphereLogLower n + sphereLogUpper n) / 2)]

/-- Bracket estimate: the Taylor bracket is O(‖s‖² x⁴). -/
theorem sphere_bracket_norm_le (s : ℂ) (n : ℕ) :
    ‖(-(Complex.exp (s * ((sphereLogUpper n : ℂ) - sphereLogLower n)) +
              Complex.exp (-(s * ((sphereLogUpper n : ℂ) - sphereLogLower n))) - 2 -
              (s * ((sphereLogUpper n : ℂ) - sphereLogLower n)) ^ 2) / 2 +
          s ^ 2 / 2 *
            (Complex.exp (-((sphereLogLower n : ℂ) + sphereLogUpper n)) -
              ((sphereLogUpper n : ℂ) - sphereLogLower n) ^ 2) +
          s ^ 2 * Complex.exp (-((sphereLogLower n : ℂ) + sphereLogUpper n)) / 4 *
            (Complex.exp ((s + 1) * ((sphereLogUpper n : ℂ) - sphereLogLower n)) +
              Complex.exp (-((s + 1) * ((sphereLogUpper n : ℂ) - sphereLogLower n))) -
              2))‖ ≤
      ‖s‖ ^ 2 * (1 / ((n : ℝ) + 1)) ^ 4 * sphereRemainderConstant ‖s‖ := by
  set x : ℝ := 1 / ((n : ℝ) + 1) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  set L : ℝ := sphereLogUpper n - sphereLogLower n with hLdef
  have hLlog : L = Real.log (1 + x) := sphere_gap_eq n
  obtain ⟨hL0, hLx⟩ := sphere_log_one_add_bounds x hx0.le
  rw [← hLlog] at hL0 hLx
  set q : ℝ := Real.exp (-(sphereLogLower n + sphereLogUpper n)) with hqdef
  have hq : q = x ^ 2 / (1 + x) := sphere_product_eq n
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hqx : q ≤ x ^ 2 := by
    rw [hq, div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg x]
  have hLc : ((sphereLogUpper n : ℂ) - sphereLogLower n) = (L : ℂ) := by
    rw [hLdef]; push_cast; ring
  have hqc : Complex.exp (-((sphereLogLower n : ℂ) + sphereLogUpper n)) = (q : ℂ) := by
    rw [hqdef, Complex.ofReal_exp]; push_cast; ring_nf
  rw [hLc, hqc]
  have hsL : ‖s * (L : ℂ)‖ ≤ ‖s‖ * x := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL0]
    exact mul_le_mul_of_nonneg_left hLx (norm_nonneg _)
  have hs1L : ‖(s + 1) * (L : ℂ)‖ ≤ (‖s‖ + 1) * x := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL0]
    have : ‖s + 1‖ ≤ ‖s‖ + 1 := by
      calc ‖s + 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = ‖s‖ + 1 := by simp
    exact mul_le_mul this hLx hL0 (by positivity)
  -- first piece
  have hE1 := sphere_exp_even_remainder_four (s * (L : ℂ))
  have hE1' : ‖(-(Complex.exp (s * (L : ℂ)) + Complex.exp (-(s * (L : ℂ))) - 2 -
      (s * (L : ℂ)) ^ 2) / 2)‖ ≤ ‖s‖ ^ 4 * x ^ 4 * Real.exp ‖s‖ := by
    rw [norm_div, norm_neg]
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h2, div_le_iff₀ (by norm_num)]
    have hpow : ‖s * (L : ℂ)‖ ^ 4 ≤ (‖s‖ * x) ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) hsL 4
    have hexp : Real.exp ‖s * (L : ℂ)‖ ≤ Real.exp ‖s‖ := by
      apply Real.exp_le_exp.mpr
      calc ‖s * (L : ℂ)‖ ≤ ‖s‖ * x := hsL
        _ ≤ ‖s‖ * 1 := mul_le_mul_of_nonneg_left hx1 (norm_nonneg _)
        _ = ‖s‖ := mul_one _
    calc _ ≤ 2 * (‖s * (L : ℂ)‖ ^ 4 * Real.exp ‖s * (L : ℂ)‖) := hE1
      _ ≤ 2 * ((‖s‖ * x) ^ 4 * Real.exp ‖s‖) := by gcongr
      _ = ‖s‖ ^ 4 * x ^ 4 * Real.exp ‖s‖ * 2 := by ring
  -- second piece
  have hmid := sphere_log_sq_vs_product x hx0 hx1
  rw [← hLlog, ← hq] at hmid
  have hE2' : ‖s ^ 2 / 2 * ((q : ℂ) - (L : ℂ) ^ 2)‖ ≤ ‖s‖ ^ 2 * x ^ 4 * 4 := by
    rw [norm_mul, norm_div, norm_pow]
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    have hql : ‖(q : ℂ) - (L : ℂ) ^ 2‖ = |q - L ^ 2| := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [h2, hql]
    calc ‖s‖ ^ 2 / 2 * |q - L ^ 2| ≤ ‖s‖ ^ 2 / 2 * (8 * x ^ 4) := by gcongr
      _ = ‖s‖ ^ 2 * x ^ 4 * 4 := by ring
  -- third piece
  have hE3 := sphere_exp_even_remainder_two ((s + 1) * (L : ℂ))
  have hE3' : ‖s ^ 2 * (q : ℂ) / 4 *
      (Complex.exp ((s + 1) * (L : ℂ)) + Complex.exp (-((s + 1) * (L : ℂ))) - 2)‖ ≤
      ‖s‖ ^ 2 * x ^ 4 * ((‖s‖ + 1) ^ 2 * Real.exp (‖s‖ + 1) / 2) := by
    rw [norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hq0]
    have h4 : ‖(4 : ℂ)‖ = 4 := by simp
    rw [h4]
    have hpow : ‖(s + 1) * (L : ℂ)‖ ^ 2 ≤ ((‖s‖ + 1) * x) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hs1L 2
    have hexp : Real.exp ‖(s + 1) * (L : ℂ)‖ ≤ Real.exp (‖s‖ + 1) := by
      apply Real.exp_le_exp.mpr
      calc ‖(s + 1) * (L : ℂ)‖ ≤ (‖s‖ + 1) * x := hs1L
        _ ≤ (‖s‖ + 1) * 1 := mul_le_mul_of_nonneg_left hx1 (by positivity)
        _ = ‖s‖ + 1 := mul_one _
    have hE3'' : ‖Complex.exp ((s + 1) * (L : ℂ)) + Complex.exp (-((s + 1) * (L : ℂ))) - 2‖ ≤
        2 * (((‖s‖ + 1) * x) ^ 2 * Real.exp (‖s‖ + 1)) := by
      calc _ ≤ _ := hE3
        _ ≤ 2 * (((‖s‖ + 1) * x) ^ 2 * Real.exp (‖s‖ + 1)) := by gcongr
    calc ‖s‖ ^ 2 * q / 4 *
          ‖Complex.exp ((s + 1) * (L : ℂ)) + Complex.exp (-((s + 1) * (L : ℂ))) - 2‖
        ≤ ‖s‖ ^ 2 * x ^ 2 / 4 * (2 * (((‖s‖ + 1) * x) ^ 2 * Real.exp (‖s‖ + 1))) := by
          gcongr
      _ = ‖s‖ ^ 2 * x ^ 4 * ((‖s‖ + 1) ^ 2 * Real.exp (‖s‖ + 1) / 2) := by ring
  calc _ ≤ _ := norm_add₃_le
    _ ≤ ‖s‖ ^ 4 * x ^ 4 * Real.exp ‖s‖ + ‖s‖ ^ 2 * x ^ 4 * 4 +
          ‖s‖ ^ 2 * x ^ 4 * ((‖s‖ + 1) ^ 2 * Real.exp (‖s‖ + 1) / 2) := by
        gcongr
    _ = ‖s‖ ^ 2 * x ^ 4 * sphereRemainderConstant ‖s‖ := by
        unfold sphereRemainderConstant
        ring

/-- MAIN termwise bound for Re s ≥ -1/2. -/
theorem sphereRemainderTerm_norm_le (s : ℂ) (hs : -1 / 2 ≤ s.re) (n : ℕ) :
    ‖sphereRemainderTerm s n‖ ≤
      6 * ‖s‖ ^ 2 * sphereRemainderConstant ‖s‖ / ((n : ℝ) + 1) ^ 2 := by
  rw [sphereRemainderTerm_eq, norm_mul, norm_mul]
  have hB := sphere_bracket_norm_le s n
  have hE := sphere_mode_exp_norm_le s hs n
  have hc : ‖(2 * (n : ℂ) + 3)‖ = 2 * (n : ℝ) + 3 := by
    have : (2 * (n : ℂ) + 3) = ((2 * (n : ℝ) + 3 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hc]
  have hK := sphereRemainderConstant_nonneg (norm_nonneg s)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (2 * (n : ℝ) + 3) * ‖Complex.exp (-s * ((sphereLogLower n : ℂ) +
          (sphereLogUpper n : ℂ)))‖ * ‖_‖
      ≤ (2 * (n : ℝ) + 3) * ((n : ℝ) + 2) *
          (‖s‖ ^ 2 * (1 / ((n : ℝ) + 1)) ^ 4 * sphereRemainderConstant ‖s‖) := by
        gcongr
    _ = ‖s‖ ^ 2 * sphereRemainderConstant ‖s‖ *
          ((2 * (n : ℝ) + 3) * ((n : ℝ) + 2) / ((n : ℝ) + 1) ^ 2) /
            ((n : ℝ) + 1) ^ 2 := by
        field_simp
    _ ≤ ‖s‖ ^ 2 * sphereRemainderConstant ‖s‖ * 6 / ((n : ℝ) + 1) ^ 2 := by
        gcongr
        rw [div_le_iff₀ (by positivity)]
        nlinarith
    _ = 6 * ‖s‖ ^ 2 * sphereRemainderConstant ‖s‖ / ((n : ℝ) + 1) ^ 2 := by ring

theorem sphere_inverse_square_summable :
    Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine h.congr (fun n => ?_)
  push_cast
  ring

theorem sphereRemainderTerm_differentiable (n : ℕ) :
    Differentiable ℂ (fun s => sphereRemainderTerm s n) := by
  unfold sphereRemainderTerm sphereNeighbourAverage
  fun_prop

/-- The remainder is holomorphic on the half-plane Re s > -1/2. -/
theorem sphereRemainder_differentiableOn :
    DifferentiableOn ℂ sphereRemainder {s : ℂ | -1 / 2 < s.re} := by
  intro s0 hs0
  set R : ℝ := ‖s0‖ + 1
  let U : Set ℂ := {s : ℂ | -1 / 2 < s.re} ∩ Metric.ball 0 R
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hs0U : s0 ∈ U := ⟨hs0, by simp [R]⟩
  have hR : 0 ≤ R := by positivity
  have hsum : Summable (fun n : ℕ =>
      6 * R ^ 2 * sphereRemainderConstant R * (1 / ((n : ℝ) + 1) ^ 2)) :=
    sphere_inverse_square_summable.mul_left _
  have hdiff : DifferentiableOn ℂ (fun w => ∑' n : ℕ, sphereRemainderTerm w n) U := by
    refine differentiableOn_tsum_of_summable_norm hsum
      (fun n => (sphereRemainderTerm_differentiable n).differentiableOn) hU ?_
    intro n w hw
    have hwre : -1 / 2 ≤ w.re := hw.1.le
    have hwR : ‖w‖ ≤ R := by
      have := hw.2
      rw [Metric.mem_ball, dist_zero_right] at this
      exact this.le
    calc ‖sphereRemainderTerm w n‖
        ≤ 6 * ‖w‖ ^ 2 * sphereRemainderConstant ‖w‖ / ((n : ℝ) + 1) ^ 2 :=
          sphereRemainderTerm_norm_le w hwre n
      _ ≤ 6 * R ^ 2 * sphereRemainderConstant R / ((n : ℝ) + 1) ^ 2 := by
          have hK := sphereRemainderConstant_mono (norm_nonneg w) hwR
          have hK0 := sphereRemainderConstant_nonneg (norm_nonneg w)
          gcongr
      _ = 6 * R ^ 2 * sphereRemainderConstant R * (1 / ((n : ℝ) + 1) ^ 2) := by ring
  exact ((hdiff s0 hs0U).differentiableAt (hU.mem_nhds hs0U)).differentiableWithinAt

theorem sphereRemainderTerm_zero (n : ℕ) : sphereRemainderTerm 0 n = 0 := by
  simp [sphereRemainderTerm, sphereNeighbourAverage]

theorem sphereRemainder_zero : sphereRemainder 0 = 0 := by
  simp [sphereRemainder, sphereRemainderTerm_zero]

/-- The explicit quadratic constant near zero. -/
def sphereRemainderQuadraticConstant : ℝ :=
  6 * sphereRemainderConstant 1 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2

/-- Quadratic vanishing at zero: ‖G(s)‖ ≤ C‖s‖² for ‖s‖ ≤ 1/2. -/
theorem sphereRemainder_norm_le_sq (s : ℂ) (hs : ‖s‖ ≤ 1 / 2) :
    ‖sphereRemainder s‖ ≤ sphereRemainderQuadraticConstant * ‖s‖ ^ 2 := by
  have hre : -1 / 2 ≤ s.re := by
    have := Complex.abs_re_le_norm s
    have := neg_abs_le s.re
    linarith
  have hs1 : ‖s‖ ≤ 1 := by linarith
  have hbound : ∀ n : ℕ, ‖sphereRemainderTerm s n‖ ≤
      6 * sphereRemainderConstant 1 * ‖s‖ ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
    intro n
    calc ‖sphereRemainderTerm s n‖
        ≤ 6 * ‖s‖ ^ 2 * sphereRemainderConstant ‖s‖ / ((n : ℝ) + 1) ^ 2 :=
          sphereRemainderTerm_norm_le s hre n
      _ ≤ 6 * ‖s‖ ^ 2 * sphereRemainderConstant 1 / ((n : ℝ) + 1) ^ 2 := by
          have hK := sphereRemainderConstant_mono (norm_nonneg s) hs1
          have hK0 := sphereRemainderConstant_nonneg (norm_nonneg s)
          gcongr
      _ = 6 * sphereRemainderConstant 1 * ‖s‖ ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by ring
  have hsum : Summable (fun n : ℕ =>
      6 * sphereRemainderConstant 1 * ‖s‖ ^ 2 * (1 / ((n : ℝ) + 1) ^ 2)) :=
    sphere_inverse_square_summable.mul_left _
  calc ‖sphereRemainder s‖
      ≤ ∑' n : ℕ, 6 * sphereRemainderConstant 1 * ‖s‖ ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) :=
        tsum_of_norm_bounded hsum.hasSum hbound
    _ = sphereRemainderQuadraticConstant * ‖s‖ ^ 2 := by
        rw [tsum_mul_left, sphereRemainderQuadraticConstant]
        ring

/-- A function vanishing quadratically at zero has derivative zero there. -/
theorem hasDerivAt_zero_of_norm_le_sq {f : ℂ → ℂ} {C r : ℝ} (hr : 0 < r)
    (hf : ∀ s : ℂ, ‖s‖ ≤ r → ‖f s‖ ≤ C * ‖s‖ ^ 2) :
    HasDerivAt f 0 0 := by
  have hf0 : f 0 = 0 := by
    have := hf 0 (by simpa using hr.le)
    simpa using this
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, hf0, sub_zero, smul_zero]
  have hO : (fun h : ℂ => f h) =O[𝓝 0] (fun h : ℂ => h ^ 2) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) hr] with h hh
    rw [Metric.mem_closedBall, dist_zero_right] at hh
    rw [norm_pow]
    exact hf h hh
  exact hO.trans_isLittleO (Asymptotics.isLittleO_pow_id one_lt_two)

/-- G'(0) = 0. -/
theorem sphereRemainder_hasDerivAt_zero : HasDerivAt sphereRemainder 0 0 :=
  hasDerivAt_zero_of_norm_le_sq (by norm_num : (0 : ℝ) < 1 / 2)
    sphereRemainder_norm_le_sq

end ArithCoh.Jorgenson.ForwardSphere
