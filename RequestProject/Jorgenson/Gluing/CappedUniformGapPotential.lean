module

public import RequestProject.Jorgenson.Gluing.CapLichnerowiczProfile

/-!
# The cap-side Lichnerowicz potential is uniformly positive (uniform gap, capped side, (A))

On the convex cap `capProfile' δ` in the cylinder variable `s = log |z|` the metric is
`e^{2φ(s)} (ds² + dθ²)`, `φ = capPhi δ`. For the NS mode `ν` of the spin operator, after the
conjugation `v = e^{-φ/2} u` (`CapLichnerowiczMode`), the energy of a mode is `¼ ∫ |v' − w v|²`
with `w = ν − φ'/2`, and its mass is `∫ e^{2φ} |v|²`. Integrating by parts,
`∫ |v' − w v|² ≥ ∫ (w² + w') |v|²` up to boundary terms, and `w' = −φ''/2` is the curvature
(Lichnerowicz) term. Here the pointwise input:

* `capPhiD_eq`: `φ' = (1 − χ(τ))/(τ + 1)` (`τ = e^{2s}/δ²`), so `0 ≤ φ' ≤ 1`, and `φ' ≤ ½` once
  `τ ≥ 1`;
* `exp_two_capPhi_le_one`: `e^{2φ} ≤ 1` (the cap is shorter than the cylinder);
* `capConst_le`: the normalising constant of the cap satisfies `e^C ≤ 8`;
* **`capPotential_ge`**: for every `ν ≥ ½`, every `δ > 0` and every `s`,
  `(1/16) e^{2φ(s)} ≤ (ν − φ'(s)/2)² − φ''(s)/2`.

The bound is **independent of `δ`** (the cap profile is scale invariant: everything is a function
of `τ`), hence uniform in the cap length `L` (`δ = capRadius L`). On the round cap (`τ ≤ 1`) it is
the curvature that pays (`−φ''/2 = τ/(τ+1)²`, `e^{2φ} = e^C τ/(τ+1)`), on the transition and the
cylinder (`τ ≥ 1`) the twist `|w| ≥ ½ − ¼`.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace ArithCoh.Jorgenson.Gluing

open ArithCoh.Archimedean

/-! ### The first derivative of the conformal factor -/

theorem capPhiD_eq {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    capPhiD δ s = (1 - capCut (capTau δ s)) / (capTau δ s + 1) := by
  have h0 := capTau_pos hδ s
  have h1 : capTau δ s + 1 ≠ 0 := by linarith
  rw [capPhiD, capLogD, capIntegrand]
  field_simp
  ring

theorem capPhiD_nonneg {δ : ℝ} (hδ : 0 < δ) (s : ℝ) : 0 ≤ capPhiD δ s := by
  rw [capPhiD_eq hδ]
  have := capCut_le_one (capTau δ s)
  have := capTau_pos hδ s
  apply div_nonneg <;> linarith

theorem capPhiD_le_one {δ : ℝ} (hδ : 0 < δ) (s : ℝ) : capPhiD δ s ≤ 1 := by
  rw [capPhiD_eq hδ, div_le_one (by linarith [capTau_pos hδ s])]
  have := capCut_nonneg (capTau δ s)
  have := capTau_pos hδ s
  linarith

theorem capPhiD_le_half {δ s : ℝ} (hδ : 0 < δ) (h : 1 ≤ capTau δ s) : capPhiD δ s ≤ 1 / 2 := by
  rw [capPhiD_eq hδ, div_le_iff₀ (by linarith)]
  have := capCut_nonneg (capTau δ s)
  linarith

/-! ### `e^{2φ} ≤ 1` -/

theorem exp_two_capPhi_eq {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    Real.exp (2 * capPhi δ s) = capTau δ s * Real.exp (capLog (capTau δ s)) := by
  rw [capPhi, show 2 * (s + capLog (capTau δ s) / 2 - Real.log δ) =
      2 * s + capLog (capTau δ s) - 2 * Real.log δ by ring,
    Real.exp_sub, Real.exp_add, show 2 * Real.log δ = Real.log (δ ^ 2) by
      rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos hδ 2), capTau]
  ring

theorem capPhi_monotone {δ : ℝ} (hδ : 0 < δ) : Monotone (capPhi δ) :=
  monotone_of_deriv_nonneg (fun s => (capPhi_hasDerivAt hδ s).differentiableAt)
    fun s => (capPhi_hasDerivAt hδ s).deriv ▸ capPhiD_nonneg hδ s

theorem capPhi_nonpos {δ : ℝ} (hδ : 0 < δ) (s : ℝ) : capPhi δ s ≤ 0 := by
  set s₂ := max s (Real.log δ + 1)
  have h2 : 2 ≤ capTau δ s₂ := by
    have hle : Real.exp (2 * (Real.log δ + 1)) ≤ Real.exp (2 * s₂) :=
      Real.exp_le_exp.mpr (by have := le_max_right s (Real.log δ + 1); linarith)
    have he : Real.exp (2 * (Real.log δ + 1)) = δ ^ 2 * Real.exp 1 ^ 2 := by
      rw [show 2 * (Real.log δ + 1) = Real.log δ + Real.log δ + 1 + 1 by ring,
        Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hδ]
      ring
    have he1 : (2 : ℝ) ≤ Real.exp 1 ^ 2 := by
      have := Real.add_one_le_exp (1 : ℝ); nlinarith
    rw [capTau, le_div_iff₀ (pow_pos hδ 2)]
    nlinarith [pow_pos hδ 2]
  calc capPhi δ s ≤ capPhi δ s₂ := capPhi_monotone hδ (le_max_left _ _)
    _ = 0 := capPhi_cyl hδ h2

theorem exp_two_capPhi_le_one {δ : ℝ} (hδ : 0 < δ) (s : ℝ) : Real.exp (2 * capPhi δ s) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith [capPhi_nonpos hδ s])

/-! ### The normalising constant -/

theorem capIntegrand_le_half {t : ℝ} (ht : 0 ≤ t) : capIntegrand t ≤ 1 / 2 := by
  rcases le_or_gt t 1 with h | h
  · rw [capIntegrand_zero h]; norm_num
  · rw [capIntegrand, div_le_iff₀ (by positivity)]
    have := capCut_le_one t
    nlinarith

theorem capIntegral_two_le : capIntegral 2 ≤ 1 := by
  unfold capIntegral
  have h := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 2)
    (capIntegrand_continuous.intervalIntegrable 0 2)
    (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 2)
    (fun t ht => capIntegrand_le_half ht.1)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

theorem capConst_le : Real.exp capConst ≤ 8 := by
  have hl : Real.log (3 / 2) ≤ 1 / 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2); linarith
  have hC : capConst ≤ 2 := by unfold capConst; linarith [capIntegral_two_le]
  calc Real.exp capConst ≤ Real.exp 2 := Real.exp_le_exp.mpr hC
    _ = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ 8 := by
      have := Real.exp_one_lt_d9
      have := Real.exp_pos 1
      nlinarith

/-! ### The potential bound -/

/-- **The cap-side Lichnerowicz potential is uniformly positive.** For `ν ≥ ½`, every `δ > 0` and
every `s`: `(1/16) e^{2φ} ≤ (ν − φ'/2)² − φ''/2`. -/
theorem capPotential_ge {δ ν : ℝ} (hδ : 0 < δ) (hν : 1 / 2 ≤ ν) (s : ℝ) :
    1 / 16 * Real.exp (2 * capPhi δ s) ≤ (ν - capPhiD δ s / 2) ^ 2 - capPhiDD δ s / 2 := by
  have hτ := capTau_pos hδ s
  rcases le_or_gt 1 (capTau δ s) with h1 | h1
  · have hD := capPhiD_le_half hδ h1
    have hw : 1 / 4 ≤ ν - capPhiD δ s / 2 := by linarith
    have hsq : 1 / 16 ≤ (ν - capPhiD δ s / 2) ^ 2 := by nlinarith
    have hDD := capPhiDD_nonpos hδ s
    have he := exp_two_capPhi_le_one hδ s
    nlinarith
  · -- the round cap: the curvature pays
    set t := capTau δ s with ht
    have hc : capCut t = 0 := capCut_zero h1.le
    have hDD : capPhiDD δ s ≤ -(2 * t / (t + 1) ^ 2) := by
      have hid := capLog_radial_identity hτ.le
      rw [hc] at hid
      have hd := deriv_capCut_nonneg t
      have : t * capLogDD t + capLogD t ≤ -(1 / (t + 1) ^ 2) := by
        rw [hid]
        have : 0 ≤ deriv capCut t / (t + 1) := div_nonneg hd (by linarith)
        have e : -(1 - 0) / (t + 1) ^ 2 = -(1 / (t + 1) ^ 2) := by ring
        linarith
      rw [capPhiDD, ← ht]
      have h2 : -(2 * t / (t + 1) ^ 2) = 2 * t * -(1 / (t + 1) ^ 2) := by ring
      rw [h2]
      exact mul_le_mul_of_nonneg_left this (by linarith)
    have hE : Real.exp (2 * capPhi δ s) = t * (Real.exp capConst / (t + 1)) := by
      rw [exp_two_capPhi_eq hδ, ← ht, capLog_cap h1.le, Real.exp_sub,
        Real.exp_log (by linarith)]
    have hC := capConst_le
    have hC0 := Real.exp_pos capConst
    have key : 1 / 16 * (t * (Real.exp capConst / (t + 1))) ≤ t / (t + 1) ^ 2 := by
      rw [show t / (t + 1) ^ 2 = t * (1 / (t + 1)) * (1 / (t + 1)) by
          field_simp,
        show 1 / 16 * (t * (Real.exp capConst / (t + 1))) =
          t * (1 / (t + 1)) * (Real.exp capConst / 16) by ring]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    rw [hE]
    have : 0 ≤ (ν - capPhiD δ s / 2) ^ 2 := sq_nonneg _
    have : t / (t + 1) ^ 2 = (2 * t / (t + 1) ^ 2) / 2 := by ring
    linarith

end ArithCoh.Jorgenson.Gluing
