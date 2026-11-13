module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Logarithm series used by the printed Green expansion (row E07 support)

* `faltingsGreen_tendsto_log_series`: for `‖w‖ ≤ 1`, `w ≠ 1`,
  `Σ_{k < M} w^{k+1}/(k+1) → -log(1 - w)` (the boundary case `‖w‖ = 1` by Dirichlet's test
  and Abel's limit theorem).
* `faltingsGreen_hasSum_lambert_log`: for `‖q‖ < 1`, `‖x q‖ < 1`,
  `Σ_k x^{k+1} q^{k+1} / ((1 - q^{k+1})(k+1)) = Σ_j -log(1 - x q^{j+1})`.
-/

@[expose] public noncomputable section

open Complex Filter Topology Finset

namespace ArithCoh.Faltings.Support

/-- The shifted Taylor series of `-log(1 - z)` on the open disc. -/
theorem faltingsGreen_hasSum_neg_log {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => z ^ (k + 1) / ((k : ℂ) + 1)) (-log (1 - z)) := by
  have h := hasSum_taylorSeries_neg_log hz
  rw [← hasSum_nat_add_iff' 1] at h
  simpa using h

/-- Geometric partial sums on the unit circle are bounded. -/
theorem faltingsGreen_norm_geom_partial_le {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ 1) (n : ℕ) :
    ‖∑ i ∈ range n, w ^ (i + 1)‖ ≤ 2 / ‖w - 1‖ := by
  have hne : w - 1 ≠ 0 := sub_ne_zero.2 hw1
  have hsum : ∑ i ∈ range n, w ^ (i + 1) = w * (w ^ n - 1) / (w - 1) := by
    rw [show ∑ i ∈ range n, w ^ (i + 1) = w * ∑ i ∈ range n, w ^ i by
      rw [Finset.mul_sum]; simp [pow_succ'], geom_sum_eq hw1, mul_div_assoc]
  rw [hsum, norm_div, norm_mul, hw, one_mul]
  gcongr
  calc ‖w ^ n - 1‖ ≤ ‖w ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hw, one_pow, norm_one]; norm_num

/-- **`Σ w^k/k → -log(1 - w)` on the closed disc minus `1`.** -/
theorem faltingsGreen_tendsto_log_series {w : ℂ} (hw : ‖w‖ ≤ 1) (hw1 : w ≠ 1) :
    Tendsto (fun M : ℕ => ∑ k ∈ range M, w ^ (k + 1) / ((k : ℂ) + 1)) atTop
      (𝓝 (-log (1 - w))) := by
  rcases hw.lt_or_eq with hlt | heq
  · exact (faltingsGreen_hasSum_neg_log hlt).tendsto_sum_nat
  -- Dirichlet's test gives convergence to some `l`.
  have hcauchy : CauchySeq fun n => ∑ i ∈ range n, (1 / ((i : ℝ) + 1)) • w ^ (i + 1) := by
    refine Antitone.cauchySeq_series_mul_of_tendsto_zero_of_bounded ?_ ?_
      (faltingsGreen_norm_geom_partial_le heq hw1)
    · intro i j hij
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hterm : ∀ i : ℕ, (1 / ((i : ℝ) + 1)) • w ^ (i + 1) = w ^ (i + 1) / ((i : ℂ) + 1) := by
    intro i
    rw [Complex.real_smul]; push_cast; ring
  simp_rw [hterm] at hl
  -- Abel's theorem identifies `l`.
  have habel := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hl
  have hslit : 1 - w ∈ slitPlane := by
    refine Or.inl ?_
    have hre : w.re ≤ 1 := (Complex.re_le_norm w).trans heq.le
    rcases hre.lt_or_eq with h | h
    · simp; linarith
    · exfalso; apply hw1
      have him : w.im = 0 := by
        have h2 := Complex.sq_norm w
        rw [heq, Complex.normSq_apply, h] at h2
        nlinarith [sq_nonneg w.im]
      exact Complex.ext h him
  have hcont : ContinuousAt (fun z : ℂ => -log (1 - z * w) / z) 1 := by
    refine ContinuousAt.div ?_ continuousAt_id one_ne_zero
    refine (ContinuousAt.neg ?_)
    refine ContinuousAt.comp (g := log) ?_ (by fun_prop)
    simpa using continuousAt_clog hslit
  have hlim : Tendsto (fun z : ℂ => -log (1 - z * w) / z) ((𝓝[<] (1 : ℝ)).map ofReal)
      (𝓝 (-log (1 - w))) := by
    have h1 := hcont.tendsto
    simp only [one_mul, div_one] at h1
    refine h1.mono_left ?_
    calc (𝓝[<] (1 : ℝ)).map ofReal ≤ (𝓝 (1 : ℝ)).map ofReal := map_mono nhdsWithin_le_nhds
      _ ≤ 𝓝 (ofReal 1) := Complex.continuous_ofReal.continuousAt
      _ = 𝓝 1 := by rw [Complex.ofReal_one]
  have heqv : (fun z : ℂ => ∑' n : ℕ, w ^ (n + 1) / ((n : ℂ) + 1) * z ^ n) =ᶠ[(𝓝[<] (1 : ℝ)).map ofReal]
      fun z : ℂ => -log (1 - z * w) / z := by
    rw [EventuallyEq, eventually_map]
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
    have hz : ‖(r : ℂ) * w‖ < 1 := by
      rw [norm_mul, heq, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
      exact hr.2
    have h := (faltingsGreen_hasSum_neg_log hz).div_const (r : ℂ)
    rw [← h.tsum_eq]
    refine tsum_congr fun n => ?_
    rw [mul_pow, pow_succ]
    field_simp
    ring
  have hl' := tendsto_nhds_unique (habel.congr' heqv) hlim
  rw [← hl']
  exact hl

/-- **Lambert/log double series.** For `‖q‖ < 1` and `‖x q‖ < 1`,
`Σ_k x^{k+1} q^{k+1}/(1 - q^{k+1}) / (k+1) = Σ_j -log(1 - x q^{j+1})`. -/
theorem faltingsGreen_hasSum_lambert_log {q x : ℂ} (hq : ‖q‖ < 1) (hxq : ‖x * q‖ < 1) :
    Summable (fun j : ℕ => -log (1 - x * q ^ (j + 1))) ∧
    HasSum (fun k : ℕ => x ^ (k + 1) * (q ^ (k + 1) / (1 - q ^ (k + 1))) / ((k : ℂ) + 1))
      (∑' j : ℕ, -log (1 - x * q ^ (j + 1))) := by
  obtain ⟨F, hF⟩ : ∃ F : ℕ × ℕ → ℂ,
      F = fun p => (x * q ^ (p.1 + 1)) ^ (p.2 + 1) / ((p.2 : ℂ) + 1) := ⟨_, rfl⟩
  have hbound : ∀ p : ℕ × ℕ, ‖F p‖ ≤ ‖q‖ ^ p.1 * ‖x * q‖ ^ (p.2 + 1) := by
    rintro ⟨j, k⟩
    simp only [hF, norm_div, norm_pow, norm_mul]
    have hk : (1 : ℝ) ≤ ‖(k : ℂ) + 1‖ := by
      rw [show (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hq0 := norm_nonneg q
    have hx0 := norm_nonneg x
    calc (‖x‖ * ‖q‖ ^ (j + 1)) ^ (k + 1) / ‖(k : ℂ) + 1‖
        ≤ (‖x‖ * ‖q‖ ^ (j + 1)) ^ (k + 1) := div_le_self (by positivity) hk
      _ = (‖q‖ ^ j) ^ (k + 1) * (‖x‖ * ‖q‖) ^ (k + 1) := by
          rw [show ‖x‖ * ‖q‖ ^ (j + 1) = ‖q‖ ^ j * (‖x‖ * ‖q‖) by ring, mul_pow]
      _ ≤ ‖q‖ ^ j * (‖x‖ * ‖q‖) ^ (k + 1) := by
          gcongr
          exact pow_le_of_le_one (by positivity) (pow_le_one₀ hq0 hq.le) (by omega)
  have h1 : Summable fun j : ℕ => ‖q‖ ^ j := summable_geometric_of_lt_one (norm_nonneg _) hq
  have h2 : Summable fun k : ℕ => ‖x * q‖ ^ (k + 1) :=
    ((summable_geometric_of_lt_one (norm_nonneg _) hxq).mul_left ‖x * q‖).congr
      fun k => (pow_succ' _ _).symm
  have hsum : Summable fun p : ℕ × ℕ => ‖q‖ ^ p.1 * ‖x * q‖ ^ (p.2 + 1) :=
    Summable.mul_of_nonneg (f := fun j : ℕ => ‖q‖ ^ j) (g := fun k : ℕ => ‖x * q‖ ^ (k + 1))
      h1 h2 (fun _ => pow_nonneg (norm_nonneg _) _) (fun _ => pow_nonneg (norm_nonneg _) _)
  have hF' : Summable F := Summable.of_norm_bounded hsum hbound
  -- fibres over `j`
  have hj : ∀ j : ℕ, HasSum (fun k => F (j, k)) (-log (1 - x * q ^ (j + 1))) := by
    intro j
    rw [hF]
    dsimp only
    refine faltingsGreen_hasSum_neg_log (z := x * q ^ (j + 1)) ?_
    calc ‖x * q ^ (j + 1)‖ = ‖x * q‖ * ‖q‖ ^ j := by
          rw [norm_mul, norm_mul, norm_pow, pow_succ]; ring
      _ ≤ ‖x * q‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hq.le) (norm_nonneg _)
      _ < 1 := (mul_one ‖x * q‖).symm ▸ hxq
  have hA := hF'.hasSum.prod_fiberwise hj
  -- fibres over `k`
  have hk : ∀ k : ℕ, HasSum (fun j => F (j, k))
      (x ^ (k + 1) * (q ^ (k + 1) / (1 - q ^ (k + 1))) / ((k : ℂ) + 1)) := by
    intro k
    have hqk : ‖q ^ (k + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
    have hg : HasSum (fun j : ℕ => x ^ (k + 1) / ((k : ℂ) + 1) * (q ^ (k + 1) * (q ^ (k + 1)) ^ j))
        (x ^ (k + 1) / ((k : ℂ) + 1) * (q ^ (k + 1) * (1 - q ^ (k + 1))⁻¹)) :=
      ((hasSum_geometric_of_norm_lt_one hqk).mul_left _).mul_left _
    have e : (fun j => F (j, k)) = fun j =>
        x ^ (k + 1) / ((k : ℂ) + 1) * (q ^ (k + 1) * (q ^ (k + 1)) ^ j) := by
      funext j
      rw [hF]
      dsimp only
      rw [mul_pow, ← pow_mul, mul_comm (j + 1), pow_mul, pow_succ']
      generalize q ^ (k + 1) = Q
      ring
    rw [e]
    convert hg using 1
    rw [div_eq_mul_inv (q ^ (k + 1))]; ring
  have hB := (hF'.comp_injective (Equiv.prodComm ℕ ℕ).injective).hasSum.prod_fiberwise
    (fun k => hk k)
  have hcomm : ∑' b, (F ∘ ⇑(Equiv.prodComm ℕ ℕ)) b = ∑' b, F b := (Equiv.prodComm ℕ ℕ).tsum_eq F
  rw [hcomm] at hB
  rw [hA.tsum_eq]
  exact ⟨hA.summable, hB⟩

end ArithCoh.Faltings.Support
