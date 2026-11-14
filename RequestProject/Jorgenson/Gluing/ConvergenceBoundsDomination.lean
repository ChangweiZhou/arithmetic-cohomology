module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# T6 estimates, part 2: the dominating function `g` and the assembly of `hdom`

* `integrableOn_Ioi_of_bounds`: a function continuous on `(0, ∞)` with `|f λ| ≤ A λ^{−1/2}` on
  `(0, 1]` and `|f λ| ≤ B λ^{−2}` on `(1, ∞)` is integrable on `(0, ∞)`;
* `exp_neg_mul_sqrt_le`: `e^{−c√λ} ≤ 720 / (c⁶ λ³)`;
* **`integrableOn_decayProfile`**: the profile
  `g(λ) = C (1 + λ^{−1/2}) (1 + √λ) e^{−c√λ}` (`c > 0`) is integrable on `(0, ∞)`;
* `decay_annulus_le`: for `ℓ ≥ 4` the annulus/half-cylinder trace-norm bound of
  `nsFibre_R_sub_halfCyl_decay`,
  `(1 + √(4μ)) e^{−ℓ/4} e^{−√(4μ) ℓ/2} ≤ 2 (1 + √μ) e^{−2√μ}`, is dominated uniformly in `ℓ`
  (hence in `m`) by the profile;
* `comparison_le_of_bounds`: `2 (K² a M + K b) ≤ 2 (K₀² M₀ α + K₀ β)` from `0 ≤ K ≤ K₀`,
  `0 ≤ M ≤ M₀`, `0 ≤ a ≤ α`, `0 ≤ b ≤ β` — with `K₀`, `M₀` the uniform constants of
  `ConvergenceBoundsDtN` and `α`, `β` profiles, this is `hdom` with `g = 2 (K₀² M₀ α + K₀ β)`
  (integrable by `integrableOn_decayProfile`).
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace ArithCoh.Jorgenson.Gluing.Convergence

/-- **Integrability from a `λ^{−1/2}` bound at `0` and a `λ^{−2}` bound at `∞`.** -/
theorem integrableOn_Ioi_of_bounds {f : ℝ → ℝ} {A B : ℝ} (hf : ContinuousOn f (Ioi 0))
    (h0 : ∀ lam ∈ Ioc (0 : ℝ) 1, |f lam| ≤ A * lam ^ (-(1 / 2 : ℝ)))
    (h1 : ∀ lam ∈ Ioi (1 : ℝ), |f lam| ≤ B * lam ^ (-2 : ℝ)) :
    IntegrableOn f (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  constructor
  · have hI : IntegrableOn (fun lam : ℝ => lam ^ (-(1 / 2 : ℝ))) (Ioc 0 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 (by norm_num)
    refine Integrable.mono' (hI.const_mul A) ?_ ?_
    · exact (hf.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with lam hl
      rw [Real.norm_eq_abs]; exact h0 lam hl
  · have hI : IntegrableOn (fun lam : ℝ => lam ^ (-2 : ℝ)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
    refine Integrable.mono' (hI.const_mul B) ?_ ?_
    · exact (hf.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hl
      rw [Real.norm_eq_abs]; exact h1 lam hl

/-- `e^{−c√λ} ≤ 720 / (c⁶ λ³)` (`e^x ≥ x⁶/6!`). -/
theorem exp_neg_mul_sqrt_le {c lam : ℝ} (hc : 0 < c) (hl : 0 < lam) :
    Real.exp (-(c * Real.sqrt lam)) ≤ 720 / (c ^ 6 * lam ^ 3) := by
  have hx : 0 ≤ c * Real.sqrt lam := by positivity
  have h := Real.pow_div_factorial_le_exp (c * Real.sqrt lam) hx 6
  have h6 : (c * Real.sqrt lam) ^ 6 = c ^ 6 * lam ^ 3 := by
    rw [mul_pow]; congr 1
    rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Real.sq_sqrt hl.le]
  rw [h6, show ((Nat.factorial 6 : ℕ) : ℝ) = 720 by norm_num [Nat.factorial]] at h
  have hpos : 0 < c ^ 6 * lam ^ 3 := by positivity
  rw [Real.exp_neg, le_div_iff₀ hpos]
  have he := Real.exp_pos (c * Real.sqrt lam)
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 720)] at h
  calc (Real.exp (c * Real.sqrt lam))⁻¹ * (c ^ 6 * lam ^ 3)
      ≤ (Real.exp (c * Real.sqrt lam))⁻¹ * (Real.exp (c * Real.sqrt lam) * 720) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.2 he.le)
    _ = 720 := by field_simp

/-- **The dominating profile is integrable**: `C (1 + λ^{−1/2}) (1 + √λ) e^{−c√λ}`. -/
theorem integrableOn_decayProfile (C : ℝ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun lam : ℝ => C * (1 + lam ^ (-(1 / 2 : ℝ))) * (1 + Real.sqrt lam) *
      Real.exp (-(c * Real.sqrt lam))) (Ioi 0) := by
  refine integrableOn_Ioi_of_bounds (A := 4 * |C|) (B := |C| * 2 * 2 * (720 / c ^ 6)) ?_ ?_ ?_
  · intro x (hx : 0 < x)
    have : ContinuousAt (fun lam : ℝ => lam ^ (-(1 / 2 : ℝ))) x :=
      Real.continuousAt_rpow_const x _ (Or.inl hx.ne')
    refine ContinuousAt.continuousWithinAt ?_
    have hs : Continuous Real.sqrt := Real.continuous_sqrt
    exact ((continuousAt_const.mul (continuousAt_const.add this)).mul
      (continuousAt_const.add hs.continuousAt)).mul
      (Real.continuous_exp.continuousAt.comp ((continuousAt_const.mul hs.continuousAt).neg))
  · intro lam ⟨hl0, hl1⟩
    have hr : 1 ≤ lam ^ (-(1 / 2 : ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl0 hl1
      (by norm_num)
    have hs : Real.sqrt lam ≤ 1 := Real.sqrt_le_one.2 hl1 |>.trans_eq' rfl
    have he : Real.exp (-(c * Real.sqrt lam)) ≤ 1 := Real.exp_le_one_iff.2
      (neg_nonpos.2 (by positivity))
    have hr0 : 0 ≤ lam ^ (-(1 / 2 : ℝ)) := by positivity
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + lam ^ (-(1 / 2 : ℝ))),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + Real.sqrt lam)]
    have h1 : 1 + lam ^ (-(1 / 2 : ℝ)) ≤ 2 * lam ^ (-(1 / 2 : ℝ)) := by linarith
    have h2 : (1 + Real.sqrt lam) * Real.exp (-(c * Real.sqrt lam)) ≤ 2 := by
      have := Real.exp_pos (-(c * Real.sqrt lam))
      nlinarith [Real.sqrt_nonneg lam]
    calc |C| * (1 + lam ^ (-(1 / 2 : ℝ))) * (1 + Real.sqrt lam) * Real.exp (-(c * Real.sqrt lam))
        = |C| * (1 + lam ^ (-(1 / 2 : ℝ))) *
          ((1 + Real.sqrt lam) * Real.exp (-(c * Real.sqrt lam))) := by ring
      _ ≤ |C| * (2 * lam ^ (-(1 / 2 : ℝ))) * 2 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2 (by positivity)
            (by positivity)
      _ = 4 * |C| * lam ^ (-(1 / 2 : ℝ)) := by ring
  · intro lam (hl : 1 < lam)
    have hl0 : 0 < lam := by linarith
    have hr : lam ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hl.le (by norm_num)
    have hr0 : 0 ≤ lam ^ (-(1 / 2 : ℝ)) := by positivity
    have hs1 : 1 ≤ Real.sqrt lam := Real.one_le_sqrt.2 hl.le
    have hsl : Real.sqrt lam ≤ lam := by
      rw [Real.sqrt_le_left hl0.le]; nlinarith
    have he := exp_neg_mul_sqrt_le hc hl0
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + lam ^ (-(1 / 2 : ℝ))),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + Real.sqrt lam)]
    have hpow : lam ^ (-2 : ℝ) = 1 / lam ^ 2 := by
      rw [Real.rpow_neg hl0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        one_div]
    rw [hpow]
    have hc6 : 0 < c ^ 6 := by positivity
    calc |C| * (1 + lam ^ (-(1 / 2 : ℝ))) * (1 + Real.sqrt lam) * Real.exp (-(c * Real.sqrt lam))
        ≤ |C| * 2 * (2 * lam) * (720 / (c ^ 6 * lam ^ 3)) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith)
            (abs_nonneg _)) (by linarith) (by positivity) (by positivity)) he
            (Real.exp_pos _).le (by positivity)
      _ = |C| * 2 * 2 * (720 / c ^ 6) * (1 / lam ^ 2) := by field_simp
      _ ≤ _ := le_rfl

/-- The fibre-side annulus bound of `nsFibre_R_sub_halfCyl_decay` is dominated uniformly in the
neck length `ℓ ≥ 4`: `(1 + √(4μ)) e^{−ℓ/4} e^{−√(4μ) ℓ/2} ≤ 2 (1 + √μ) e^{−2√μ}`. -/
theorem decay_annulus_le {μ ℓ : ℝ} (hℓ : 4 ≤ ℓ) :
    (1 + Real.sqrt (4 * μ)) * Real.exp (-(ℓ / 4)) * Real.exp (-(Real.sqrt (4 * μ) * ℓ / 2)) ≤
      2 * (1 + Real.sqrt μ) * Real.exp (-(2 * Real.sqrt μ)) := by
  have h4 : Real.sqrt (4 * μ) = 2 * Real.sqrt μ := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [h4]
  have hs := Real.sqrt_nonneg μ
  have e1 : Real.exp (-(ℓ / 4)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have e2 : Real.exp (-(2 * Real.sqrt μ * ℓ / 2)) ≤ Real.exp (-(2 * Real.sqrt μ)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hp : 0 ≤ 1 + 2 * Real.sqrt μ := by linarith
  calc (1 + 2 * Real.sqrt μ) * Real.exp (-(ℓ / 4)) * Real.exp (-(2 * Real.sqrt μ * ℓ / 2))
      ≤ (1 + 2 * Real.sqrt μ) * 1 * Real.exp (-(2 * Real.sqrt μ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left e1 hp) e2 (Real.exp_pos _).le (by linarith)
    _ ≤ 2 * (1 + Real.sqrt μ) * Real.exp (-(2 * Real.sqrt μ)) := by
        have := Real.exp_pos (-(2 * Real.sqrt μ))
        nlinarith

/-- **Assembly of `hdom`.** -/
theorem comparison_le_of_bounds {K M a b K₀ M₀ α β : ℝ} (hK : 0 ≤ K) (hKK : K ≤ K₀)
    (hM : 0 ≤ M) (hMM : M ≤ M₀) (ha : 0 ≤ a) (haa : a ≤ α) (hb : 0 ≤ b) (hbb : b ≤ β) :
    2 * (K ^ 2 * a * M + K * b) ≤ 2 * (K₀ ^ 2 * M₀ * α + K₀ * β) := by
  have h1 : K ^ 2 ≤ K₀ ^ 2 := pow_le_pow_left₀ hK hKK 2
  have h2 : K ^ 2 * a * M ≤ K₀ ^ 2 * M₀ * α := by
    have : K ^ 2 * a ≤ K₀ ^ 2 * α := mul_le_mul h1 haa ha (by nlinarith)
    calc K ^ 2 * a * M ≤ K₀ ^ 2 * α * M₀ :=
          mul_le_mul this hMM hM (by nlinarith [sq_nonneg K₀])
      _ = _ := by ring
  have h3 : K * b ≤ K₀ * β := mul_le_mul hKK hbb hb (hK.trans hKK)
  linarith

end ArithCoh.Jorgenson.Gluing.Convergence
