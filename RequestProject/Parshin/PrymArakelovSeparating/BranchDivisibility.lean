import RequestProject.Parshin.PrymSeparating.AnalyticVanishing
import RequestProject.Parshin.PrymBoundaryAnalytic.UniformAnalyticBounds
import RequestProject.Parshin.PrymArakelovSeparating.CollarIntegrals
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace ArithCoh.Parshin.PrymArakelovSeparating

/-- An actual parameter-dependent convergent power series in the opposite
branch coordinate. Its production from a joint holomorphic function is a
separate obligation. -/
def branchSeries {U : Type*} (a : U → ℕ → ℂ) (u : U) (v : ℂ) : ℂ :=
  ∑' n, a u n * v ^ n

def branchQuotient {U : Type*} (a : U → ℕ → ℂ) (u : U) (v : ℂ) : ℂ :=
  ∑' n, a u (n + 1) * v ^ n

theorem branch_series_zero {U : Type*} (a : U → ℕ → ℂ) (u : U) :
    branchSeries a u 0 = a u 0 := by
  rw [branchSeries, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

theorem branch_series_term_bound {U : Type*} (a : U → ℕ → ℂ) (M q : ℝ)
    (ha : ∀ u n, ‖a u n‖ ≤ M * q ^ n) (u : U) (v : ℂ) (n : ℕ) :
    ‖a u n * v ^ n‖ ≤ M * (q * ‖v‖) ^ n := by
  rw [norm_mul, norm_pow]
  calc
    _ ≤ (M * q ^ n) * ‖v‖ ^ n :=
      mul_le_mul_of_nonneg_right (ha u n) (pow_nonneg (norm_nonneg _) _)
    _ = _ := by rw [mul_pow]; ring

theorem branch_series_summable {U : Type*} (a : U → ℕ → ℂ) (M q : ℝ)
    (hq : 0 ≤ q) (ha : ∀ u n, ‖a u n‖ ≤ M * q ^ n) (u : U) (v : ℂ)
    (hv : q * ‖v‖ < 1) : Summable (fun n => ‖a u n * v ^ n‖) := by
  exact PrymBoundaryAnalytic.summable_norm_of_geometric_bound _ M (q * ‖v‖)
    (mul_nonneg hq (norm_nonneg _)) hv (branch_series_term_bound a M q ha u v)

/-- Whole-branch vanishing, rather than merely vanishing at one point, kills
the constant coefficient at every branch parameter. -/
theorem whole_branch_zero_coefficient {U : Type*} (a : U → ℕ → ℂ)
    (hzero : ∀ u, branchSeries a u 0 = 0) : ∀ u, a u 0 = 0 := by
  intro u
  simpa only [branch_series_zero] using hzero u

theorem branch_quotient_term_bound {U : Type*} (a : U → ℕ → ℂ) (M q : ℝ)
    (ha : ∀ u n, ‖a u n‖ ≤ M * q ^ n) (u : U) (v : ℂ) (n : ℕ) :
    ‖a u (n + 1) * v ^ n‖ ≤ (M * q) * (q * ‖v‖) ^ n := by
  rw [norm_mul, norm_pow]
  calc
    _ ≤ (M * q ^ (n + 1)) * ‖v‖ ^ n :=
      mul_le_mul_of_nonneg_right (ha u (n + 1)) (pow_nonneg (norm_nonneg _) _)
    _ = _ := by rw [pow_succ, mul_pow]; ring

theorem branch_quotient_summable {U : Type*} (a : U → ℕ → ℂ) (M q : ℝ)
    (hq : 0 ≤ q) (ha : ∀ u n, ‖a u n‖ ≤ M * q ^ n) (u : U) (v : ℂ)
    (hv : q * ‖v‖ < 1) : Summable (fun n => ‖a u (n + 1) * v ^ n‖) := by
  exact PrymBoundaryAnalytic.summable_norm_of_geometric_bound _ (M * q) (q * ‖v‖)
    (mul_nonneg hq (norm_nonneg _)) hv (branch_quotient_term_bound a M q ha u v)

/-- The quotient is constructed by shifting the actual coefficients; no
divisibility or bounded quotient is assumed in the conclusion. -/
theorem branch_series_divisible {U : Type*} (a : U → ℕ → ℂ) (M q : ℝ)
    (hq : 0 ≤ q) (ha : ∀ u n, ‖a u n‖ ≤ M * q ^ n)
    (hzero : ∀ u, branchSeries a u 0 = 0) (u : U) (v : ℂ)
    (hv : q * ‖v‖ < 1) : branchSeries a u v = v * branchQuotient a u v := by
  have hs := (branch_series_summable a M q hq ha u v hv).of_norm
  rw [branchSeries, hs.tsum_eq_zero_add, whole_branch_zero_coefficient a hzero u]
  simp only [zero_mul, zero_add]
  rw [branchQuotient, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [pow_succ]
  ring

/-- A common geometric coefficient bound gives a uniform quotient bound
over all branch parameters and a smaller fixed v-disk. -/
theorem branch_quotient_uniform_bound {U : Type*} (a : U → ℕ → ℂ) (M q : ℝ)
    (hM : 0 ≤ M) (hq : 0 ≤ q) (ha : ∀ u n, ‖a u n‖ ≤ M * q ^ n)
    (u : U) (v : ℂ) (hv : q * ‖v‖ ≤ 1 / 2) :
    ‖branchQuotient a u v‖ ≤ 2 * M * q := by
  have hθ : 0 ≤ q * ‖v‖ := mul_nonneg hq (norm_nonneg _)
  have hθ₁ : q * ‖v‖ < 1 := by linarith
  have hs := branch_quotient_summable a M q hq ha u v hθ₁
  have hb := (summable_geometric_of_lt_one hθ hθ₁).mul_left (M * q)
  calc
    _ ≤ ∑' n, ‖a u (n + 1) * v ^ n‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n, (M * q) * (q * ‖v‖) ^ n :=
      hs.tsum_le_tsum (branch_quotient_term_bound a M q ha u v) hb
    _ = (M * q) / (1 - q * ‖v‖) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hθ hθ₁]
      rfl
    _ ≤ 2 * M * q := (div_le_iff₀ (by linarith : 0 < 1 - q * ‖v‖)).mpr (by
      have hp : 0 ≤ M * q := mul_nonneg hM hq
      nlinarith)

theorem branch_series_uniform_v_bound {U : Type*} (a : U → ℕ → ℂ) (M q : ℝ)
    (hM : 0 ≤ M) (hq : 0 ≤ q) (ha : ∀ u n, ‖a u n‖ ≤ M * q ^ n)
    (hzero : ∀ u, branchSeries a u 0 = 0) (u : U) (v : ℂ)
    (hv : q * ‖v‖ ≤ 1 / 2) : ‖branchSeries a u v‖ ≤ (2 * M * q) * ‖v‖ := by
  rw [branch_series_divisible a M q hq ha hzero u v (by linarith), norm_mul]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left
    (branch_quotient_uniform_bound a M q hM hq ha u v hv) (norm_nonneg v)

/-- The preceding construction feeds the collar integral estimate without a
separate assumed bounded quotient or branch divisibility. Only the geometric
coefficient-series representation and metric comparison are still inputs. -/
theorem branch_series_collar_upper {U : Type*} (a : U → ℕ → ℂ) (M q : ℝ)
    (hM : 0 ≤ M) (hq : 0 ≤ q) (ha : ∀ u n, ‖a u n‖ ≤ M * q ^ n)
    (hzero : ∀ u, branchSeries a u 0 = 0)
    (u : ℝ → U) (v : ℝ → ℂ) (H : ℝ → ℝ) (A b L B : ℝ)
    (hL : 0 ≤ L) (hb : b < 2) (hB : 0 ≤ B)
    (hint : IntervalIntegrable
      (fun x => ‖branchSeries a (u x) (v x)‖ ^ 2 * H x) MeasureTheory.volume 0 L)
    (hsmall : ∀ x ∈ Set.Icc 0 L, q * ‖v x‖ ≤ 1 / 2)
    (hv : ∀ x ∈ Set.Icc 0 L, ‖v x‖ = Real.exp (-(L - x)))
    (hHnonneg : ∀ x ∈ Set.Icc 0 L, 0 ≤ H x)
    (hH : ∀ x ∈ Set.Icc 0 L, H x ≤ B * collarWeight A b L x) :
    (∫ x in (0 : ℝ)..L, ‖branchSeries a (u x) (v x)‖ ^ 2 * H x) ≤
      (2 * M * q) ^ 2 * B * (Real.exp ((A - b) * L) / (2 - b)) := by
  have heq : Set.EqOn
      (fun x => ‖branchSeries a (u x) (v x)‖ ^ 2 * H x)
      (fun x => ‖v x * branchQuotient a (u x) (v x)‖ ^ 2 * H x)
      (Set.Icc 0 L) := by
    intro x hx
    dsimp only
    rw [branch_series_divisible a M q hq ha hzero (u x) (v x)
      (by linarith [hsmall x hx])]
  have hint' := hint.congr (g := fun x =>
      ‖v x * branchQuotient a (u x) (v x)‖ ^ 2 * H x) (by
    intro x hx
    rw [Set.uIoc_of_le hL] at hx
    exact heq ⟨hx.1.le, hx.2⟩)
  have hi : (∫ x in (0 : ℝ)..L, ‖branchSeries a (u x) (v x)‖ ^ 2 * H x) =
      ∫ x in (0 : ℝ)..L, ‖v x * branchQuotient a (u x) (v x)‖ ^ 2 * H x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hL] at hx
    exact heq hx
  rw [hi]
  exact divisible_coefficient_collar_upper v (fun x => branchQuotient a (u x) (v x))
    H A b L (2 * M * q) B hL hb (by positivity) hB hint' hv
    (fun x hx => branch_quotient_uniform_bound a M q hM hq ha (u x) (v x) (hsmall x hx))
    hHnonneg hH

/-- The actual collar remains inside the smaller coefficient disk when its
fixed cutoff is chosen with q exp(-cutoff) ≤ 1/2. This works for q > 1. -/
theorem opposite_branch_small_on_cutoff (v : ℝ → ℂ) (q L cutoff : ℝ)
    (hq : 0 ≤ q) (hcutoff : q * Real.exp (-cutoff) ≤ 1 / 2)
    (hv : ∀ x ∈ Set.Icc cutoff (L - cutoff), ‖v x‖ = Real.exp (-(L - x))) :
    ∀ x ∈ Set.Icc cutoff (L - cutoff), q * ‖v x‖ ≤ 1 / 2 := by
  intro x hx
  rw [hv x hx]
  exact (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith [hx.2])) hq).trans hcutoff

/-- Constructed branch divisibility controls the actual cutoff collar. All
coefficient and metric hypotheses are confined to that collar; the larger
model interval appears only in the exponential majorant's proved bound. -/
theorem branch_series_cutoff_collar_upper {U : Type*} (a : U → ℕ → ℂ) (M q : ℝ)
    (hM : 0 ≤ M) (hq : 0 ≤ q)
    (u : ℝ → U) (v : ℝ → ℂ) (H : ℝ → ℝ) (A b L cutoff B : ℝ)
    (hcutoff : 0 ≤ cutoff) (hcutoffL : 2 * cutoff ≤ L) (hb : b < 2) (hB : 0 ≤ B)
    (ha : ∀ x ∈ Set.Icc cutoff (L - cutoff), ∀ n, ‖a (u x) n‖ ≤ M * q ^ n)
    (hzero : ∀ x ∈ Set.Icc cutoff (L - cutoff), branchSeries a (u x) 0 = 0)
    (hint : IntervalIntegrable
      (fun x => ‖branchSeries a (u x) (v x)‖ ^ 2 * H x)
      MeasureTheory.volume cutoff (L - cutoff))
    (hsmall : ∀ x ∈ Set.Icc cutoff (L - cutoff), q * ‖v x‖ ≤ 1 / 2)
    (hv : ∀ x ∈ Set.Icc cutoff (L - cutoff), ‖v x‖ = Real.exp (-(L - x)))
    (hHnonneg : ∀ x ∈ Set.Icc cutoff (L - cutoff), 0 ≤ H x)
    (hH : ∀ x ∈ Set.Icc cutoff (L - cutoff), H x ≤ B * collarWeight A b L x) :
    (∫ x in cutoff..(L - cutoff), ‖branchSeries a (u x) (v x)‖ ^ 2 * H x) ≤
      (2 * M * q) ^ 2 * B * (Real.exp ((A - b) * L) / (2 - b)) := by
  have hle : cutoff ≤ L - cutoff := by linarith
  have heq : Set.EqOn
      (fun x => ‖branchSeries a (u x) (v x)‖ ^ 2 * H x)
      (fun x => ‖v x * branchQuotient a (u x) (v x)‖ ^ 2 * H x)
      (Set.Icc cutoff (L - cutoff)) := by
    intro x hx
    dsimp only
    have hdiv := branch_series_divisible (fun (_ : Unit) => a (u x)) M q hq
      (fun _ n => ha x hx n) (fun _ => hzero x hx) () (v x)
      (by linarith [hsmall x hx])
    have hdiv' : branchSeries a (u x) (v x) =
        v x * branchQuotient a (u x) (v x) := hdiv
    rw [hdiv']
  have hint' := hint.congr (g := fun x =>
      ‖v x * branchQuotient a (u x) (v x)‖ ^ 2 * H x) (by
    intro x hx
    rw [Set.uIoc_of_le hle] at hx
    exact heq ⟨hx.1.le, hx.2⟩)
  have hi : (∫ x in cutoff..(L - cutoff), ‖branchSeries a (u x) (v x)‖ ^ 2 * H x) =
      ∫ x in cutoff..(L - cutoff), ‖v x * branchQuotient a (u x) (v x)‖ ^ 2 * H x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    exact heq hx
  rw [hi]
  exact divisible_coefficient_cutoff_collar_upper v
    (fun x => branchQuotient a (u x) (v x)) H A b L cutoff (2 * M * q) B
    hcutoff hcutoffL hb (by positivity) hB hint' hv
    (fun x hx => branch_quotient_uniform_bound (fun (_ : Unit) => a (u x))
      M q hM hq (fun _ n => ha x hx n) () (v x) (hsmall x hx))
    hHnonneg hH

/-- Actual analytic vertical germs factor at every point of the central
branch. This alone does not prove joint analyticity or a uniform bound. -/
theorem analytic_vertical_branch_factor {U : Type*} (F : U → ℂ → ℂ)
    (hF : ∀ u, AnalyticAt ℂ (F u) 0) (hzero : ∀ u, F u 0 = 0) :
    ∃ G : U → ℂ → ℂ, ∀ u, AnalyticAt ℂ (G u) 0 ∧
      ∀ᶠ v in 𝓝 0, F u v = v * G u v := by
  have h := fun u => PrymSeparating.analytic_vanishing_factor (F u) (hF u) (hzero u)
  choose G hG using h
  exact ⟨G, hG⟩

/-- Vanishing only at the node cannot imply opposite-branch divisibility. -/
theorem node_zero_not_branch_divisibility :
    (fun (u : ℂ) (_ : ℂ) => u) 0 0 = 0 ∧
    ¬ ∃ G : ℂ → ℂ → ℂ, ∀ u v, u = v * G u v := by
  constructor
  · rfl
  · rintro ⟨G, hG⟩
    have h := hG 1 0
    simp at h

end ArithCoh.Parshin.PrymArakelovSeparating
