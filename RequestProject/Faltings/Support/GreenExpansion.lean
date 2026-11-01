module

public import RequestProject.Faltings.Elliptic.TorusGreenNormalization
public import RequestProject.Faltings.Support.GreenExpansionRows
public import RequestProject.Faltings.Support.GreenExpansionLog
public import RequestProject.Faltings.Support.GreenExpansionProduct

/-!
# The printed Fourier expansion of the genus-one Green function (row E07, item 6c)

`faltingsEllipticPrintedGreenExpansion (hτ : 0 < τ.im) : FaltingsEllipticPrintedGreenExpansion τ`.

Writing `z = s + tτ` (`s = x - ya/b`, `t = y/b`), the `m`-th row `Σ_n T(m, n)` is computed by
Poisson summation (`GreenExpansionRows`); the rows `±K` add up to `(Re A_K + Re B_K)/K`,
the row `0` to `πb B₂(t)`. The symmetric partial sums are then the partial sums of
`-πb B₂(t) - Σ_K Re(W^K/K) - Σ_K Re(Lambert terms)`, whose limit is the product formula of `g_τ`
(`GreenExpansionProduct`) by the logarithm series (`GreenExpansionLog`; at `t = 0` the series
`Σ W^K/K`, `|W| = 1`, converges conditionally, by Dirichlet and Abel). Periodicity reduces to
`0 ≤ t < 1`.
-/

@[expose] public noncomputable section

open Complex Filter Topology Finset
open scoped Real

namespace ArithCoh.Faltings.Support

open ArithCoh.Faltings.Elliptic

/-- Symmetric sums over `[-M, M]` as the `0` term plus the `±(k+1)` pairs. -/
theorem faltingsGreen_sum_Icc_symm (R : ℤ → ℂ) (M : ℕ) :
    ∑ m ∈ Finset.Icc (-(M : ℤ)) M, R m =
      R 0 + ∑ k ∈ range M, (R ((k : ℤ) + 1) + R (-((k : ℤ) + 1))) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hset : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
        insert ((M : ℤ) + 1) (insert (-((M : ℤ) + 1)) (Finset.Icc (-(M : ℤ)) M)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    have h1 : ((M : ℤ) + 1) ∉ insert (-((M : ℤ) + 1)) (Finset.Icc (-(M : ℤ)) M) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have h2 : (-((M : ℤ) + 1)) ∉ Finset.Icc (-(M : ℤ)) M := by
      simp only [Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert h1, Finset.sum_insert h2, ih, Finset.sum_range_succ]
    ring

/-- Summability of the row `m = K`. -/
theorem faltingsGreenTerm_summable_pos {τ : ℂ} (hτ : 0 < τ.im) (s : ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) (k : ℕ) :
    Summable (fun n : ℤ => faltingsGreenTerm τ s t ((k : ℤ) + 1) n) := by
  have h := (Equiv.neg ℤ).summable_iff.2 (faltingsGreenTerm_hasSum_row_neg hτ s ht0 ht1 k).summable
  have h2 := Complex.summable_conj.2 h
  convert h2 using 1
  funext n
  simp only [Function.comp_apply, Equiv.neg_apply]
  exact (faltingsGreenTerm_conj_neg τ s t _ n).symm

/-- **The expansion for `0 ≤ t < 1`.** -/
theorem faltingsGreen_tendsto_expansion_strip {τ : ℂ} (hτ : 0 < τ.im) {s t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hlat : ∀ j k : ℤ, (s : ℂ) + t * τ ≠ j + k * τ) :
    Tendsto (fun M : ℕ => -∑ m ∈ Finset.Icc (-(M : ℤ)) M, ∑' n : ℤ, faltingsGreenTerm τ s t m n)
      atTop (𝓝 (faltingsEllipticTorusGreen τ ((s : ℂ) + t * τ) : ℂ)) := by
  set W := cexp (2 * π * I * ((s : ℂ) + t * τ)) with hW
  set q := cexp (2 * π * I * τ) with hq
  set b := τ.im with hb
  have hWn : ‖W‖ = Real.exp (-2 * π * t * b) := by
    rw [hW, Complex.norm_exp]; congr 1; simp [Complex.mul_re, hb]; ring
  have hWin : ‖cexp (-(2 * π * I * ((s : ℂ) + t * τ)))‖ = Real.exp (2 * π * t * b) := by
    rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, hb]; ring
  have hqn : ‖q‖ = Real.exp (-2 * π * b) := by
    rw [hq, Complex.norm_exp]; congr 1; simp [Complex.mul_re, hb]
  have hpi := Real.pi_pos
  have hqlt : ‖q‖ < 1 := by rw [hqn, Real.exp_lt_one_iff]; nlinarith
  have hWle : ‖W‖ ≤ 1 := by
    rw [hWn, Real.exp_le_one_iff]; have := mul_nonneg ht0 hτ.le; nlinarith
  have hW1 : W ≠ 1 := by
    intro h
    obtain ⟨j, hj⟩ := faltingsElliptic_cexp_two_pi_I_eq_one h
    exact hlat j 0 (by rw [hj]; simp)
  have hWq : ‖W * q‖ < 1 := by
    rw [norm_mul, hWn, hqn, ← Real.exp_add, Real.exp_lt_one_iff]
    have := mul_nonneg ht0 hτ.le; nlinarith
  have hWiq : ‖cexp (-(2 * π * I * ((s : ℂ) + t * τ))) * q‖ < 1 := by
    rw [norm_mul, hWin, hqn, ← Real.exp_add, Real.exp_lt_one_iff]
    have : 0 < (1 - t) * b := mul_pos (by linarith) hτ
    nlinarith
  obtain ⟨hsA, hLA⟩ := faltingsGreen_hasSum_lambert_log hqlt hWq
  obtain ⟨hsB, hLB⟩ := faltingsGreen_hasSum_lambert_log hqlt hWiq
  have hlogW := faltingsGreen_tendsto_log_series hWle hW1
  -- the three real limits
  have hT1 := (Complex.continuous_re.tendsto _).comp hlogW
  have hT2 := (Complex.continuous_re.tendsto _).comp hLA.tendsto_sum_nat
  have hT3 := (Complex.continuous_re.tendsto _).comp hLB.tendsto_sum_nat
  have hT := ((hT1.add hT2).add hT3).const_add (π * b * (t ^ 2 - t + 1 / 6))
  have hT' := (Complex.continuous_ofReal.tendsto _).comp hT.neg
  -- identify the limit
  have hlim : ((-(π * b * (t ^ 2 - t + 1 / 6) + ((-log (1 - W)).re +
      (∑' j : ℕ, -log (1 - W * q ^ (j + 1))).re +
      (∑' j : ℕ, -log (1 - cexp (-(2 * π * I * ((s : ℂ) + t * τ))) * q ^ (j + 1))).re)) : ℝ) : ℂ) =
      (faltingsEllipticTorusGreen τ ((s : ℂ) + t * τ) : ℂ) := by
    rw [faltingsGreen_torusGreen_eq_log_series hτ ht0 ht1 hlat, Complex.re_tsum hsA,
      Complex.re_tsum hsB]
    simp only [Complex.neg_re, Complex.log_re, tsum_neg]
    rw [← hW, ← hq, ← hb]
    push_cast
    ring
  rw [← hlim]
  refine hT'.congr fun M => ?_
  -- identify the partial sums
  simp only [Function.comp_apply]
  rw [faltingsGreen_sum_Icc_symm, (faltingsGreenTerm_hasSum_row_zero τ s ⟨ht0, ht1.le⟩).tsum_eq]
  have hpair : ∀ k ∈ range M, (∑' n : ℤ, faltingsGreenTerm τ s t ((k : ℤ) + 1) n) +
      ∑' n : ℤ, faltingsGreenTerm τ s t (-((k : ℤ) + 1)) n =
      (((W ^ (k + 1) / ((k : ℂ) + 1)).re +
        (W ^ (k + 1) * (q ^ (k + 1) / (1 - q ^ (k + 1))) / ((k : ℂ) + 1)).re +
        (cexp (-(2 * π * I * ((s : ℂ) + t * τ))) ^ (k + 1) * (q ^ (k + 1) / (1 - q ^ (k + 1))) /
          ((k : ℂ) + 1)).re : ℝ) : ℂ) := by
    intro k _
    rw [← (faltingsGreenTerm_summable_pos hτ s ht0 ht1 k).tsum_add
      (faltingsGreenTerm_hasSum_row_neg hτ s ht0 ht1 k).summable,
      (faltingsGreenTerm_row_pair hτ s ht0 ht1 k).tsum_eq]
    congr 1
    have hk1 : ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    have hqk : 1 - q ^ (k + 1) ≠ 0 := by
      intro h
      have : ‖q ^ (k + 1)‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
      rw [norm_pow] at this
      have : ‖q‖ ^ (k + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hqlt (Nat.succ_ne_zero k)
      linarith
    have hid : W ^ (k + 1) / (1 - q ^ (k + 1)) =
        W ^ (k + 1) + W ^ (k + 1) * (q ^ (k + 1) / (1 - q ^ (k + 1))) := by
      field_simp; ring
    rw [hk1, Complex.div_ofReal_re, Complex.div_ofReal_re, Complex.div_ofReal_re, ← hW, ← hq,
      hid, Complex.add_re, mul_div_assoc]
    ring
  rw [Finset.sum_congr rfl hpair]
  simp only [Complex.re_sum]
  push_cast
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]

/-- `g_τ` is invariant under `z ↦ z + kτ`, `k ∈ ℤ`. -/
theorem faltingsGreen_torusGreen_add_int_mul_tau {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) (k : ℤ) :
    faltingsEllipticTorusGreen τ (w + k * τ) = faltingsEllipticTorusGreen τ w := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show w + ((k + 1 : ℤ) : ℂ) * τ = (w + (k : ℂ) * τ) + τ by push_cast; ring,
      faltingsEllipticTorusGreen_add_tau hτ]
    exact_mod_cast ih
  | pred k ih =>
    rw [← ih]
    have h := faltingsEllipticTorusGreen_add_tau hτ (w + ((-(k : ℤ) - 1 : ℤ) : ℂ) * τ)
    rw [show w + ((-(k : ℤ) - 1 : ℤ) : ℂ) * τ + τ = w + ((-(k : ℤ) : ℤ) : ℂ) * τ by
      push_cast; ring] at h
    exact h.symm

/-- **Item 6c (E07, p. 418)**: the printed, conditionally convergent Fourier expansion of the
genus-one Green function holds for every `τ` in the upper half plane. -/
theorem faltingsEllipticPrintedGreenExpansion_of_im_pos {τ : ℂ} (hτ : 0 < τ.im) :
    FaltingsEllipticPrintedGreenExpansion τ := by
  intro z hz
  set s0 : ℝ := z.re - z.im * τ.re / τ.im with hs0
  set t0 : ℝ := z.im / τ.im with ht0
  set k : ℤ := ⌊t0⌋ with hk
  set t : ℝ := Int.fract t0 with ht
  have htt : t0 = t + k := by rw [ht, hk, Int.fract_add_floor]
  have hz' : z = ((s0 : ℂ) + t * τ) + k * τ := by
    have hb : τ.im ≠ 0 := hτ.ne'
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.intCast_re, Complex.intCast_im]
      have htk : t = t0 - k := by linarith [htt]
      rw [htk, hs0, ht0]
      field_simp
      ring
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        zero_mul, add_zero, zero_add, Complex.intCast_re, Complex.intCast_im]
      have htk : t = t0 - k := by linarith [htt]
      rw [htk, ht0]
      field_simp
      ring
  have hlat : ∀ j k' : ℤ, (s0 : ℂ) + t * τ ≠ j + k' * τ := by
    intro j k' h
    exact hz j (k' + k) (by rw [hz', h]; push_cast; ring)
  have hg : faltingsEllipticTorusGreen τ z = faltingsEllipticTorusGreen τ ((s0 : ℂ) + t * τ) := by
    rw [hz', faltingsGreen_torusGreen_add_int_mul_tau hτ]
  have hft0 : 0 ≤ t := Int.fract_nonneg t0
  have hft1 : t < 1 := Int.fract_lt_one t0
  clear_value t k
  have key := faltingsGreen_tendsto_expansion_strip hτ hft0 hft1 hlat
  rw [hg]
  convert key using 1
  funext M
  congr 1
  refine Finset.sum_congr rfl fun m _ => tsum_congr fun n => ?_
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    simp [faltingsGreenTerm]
  · unfold faltingsGreenTerm
    congr 2
    rw [htt]
    have h1 : cexp (-(2 * π * I * ((m : ℂ) * (s0 : ℂ) + (n : ℂ) * ((t + k : ℝ) : ℂ)))) =
        cexp (-(2 * π * I * ((m : ℂ) * (s0 : ℂ) + (n : ℂ) * (t : ℂ)))) *
          cexp (((-(n * k) : ℤ) : ℂ) * (2 * π * I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h1, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end ArithCoh.Faltings.Support
