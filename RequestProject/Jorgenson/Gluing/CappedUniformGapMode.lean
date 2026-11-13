module

public import RequestProject.Jorgenson.Gluing.CappedUniformGapPotential
public import RequestProject.Jorgenson.Gluing.UniformGapMode

/-!
# The cap-side mode inequalities (uniform gap, capped side, (A))

One NS mode `ν ∈ ½ + ℤ` of the spin operator on the cap + cylinder `[s₀, S]` (`s = log |z|`,
conformal factor `φ = capPhi δ`), in the unitary frame `v = e^{-φ/2} u`: energy
`∫ |v' − w v|²`, `w = ν − φ'/2`, mass `∫ e^{2φ} |v|²`. Only the **outer** end `S` carries a
boundary condition (`v(S) = 0`); at the inner end `s₀` (towards the cap tip) there is none.

* `mode_weighted_ge` (generic): if `ρ ≤ w² + w'` on `[s₀, S]`, `w(s₀) ≥ 0` and `v(S) = 0`, then
  `∫ ρ |v|² ≤ ∫ |v' − w v|²` (`|v' − wv|² = |v'|² + (w² + w')|v|² − (w|v|²)'`; the boundary term
  at `s₀` has the good sign);
* `mode_neg_ge` (generic): if `w ≤ −½` on `[s₀, S]` and `v(S) = 0`, then
  `∫ |v|² ≤ 2 |v(s₀)|² + 4 ∫ |v' − w v|²` (from `(|v|²)' = 2w|v|² + 2⟪v, v' − wv⟫`);
* **`capMode_pos_ge`**: `ν ≥ ½`: `(1/16) ∫ e^{2φ} |v|² ≤ ∫ |v' − w v|²` — Lichnerowicz on the cap
  (`capPotential_ge`), twist on the cylinder; no condition at `s₀`;
* **`capMode_neg_ge`**: `ν ≤ −½`: `∫ e^{2φ} |v|² ≤ 2 |v(s₀)|² + 4 ∫ |v' − w v|²`.

All constants are absolute: uniform in `δ` (the cap length) and in the interval.
-/

@[expose] public noncomputable section

open scoped Real Topology Interval InnerProductSpace ContDiff
open Set MeasureTheory Filter intervalIntegral

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.UniformGap

open ArithCoh.Jorgenson.Gluing

/-! ### Generic mode inequalities -/

section Generic

variable {s₀ S : ℝ} {v v' : ℝ → ℂ}

theorem intervalIntegrable_of_continuousOn_Icc (h : s₀ ≤ S) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc s₀ S)) : IntervalIntegrable f volume s₀ S :=
  hf.intervalIntegrable_of_Icc h

/-- **The Robin-type mode inequality**: `∫ ρ |v|² ≤ ∫ |v' − w v|²` when `ρ ≤ w² + w'`,
`w(s₀) ≥ 0`, `v(S) = 0`. -/
theorem mode_weighted_ge (h : s₀ ≤ S) {w w' ρ : ℝ → ℝ}
    (hv : ∀ t ∈ Icc s₀ S, HasDerivAt v (v' t) t) (hv' : ContinuousOn v' (Icc s₀ S))
    (hw : ∀ t ∈ Icc s₀ S, HasDerivAt w (w' t) t) (hw' : ContinuousOn w' (Icc s₀ S))
    (hρ : ContinuousOn ρ (Icc s₀ S)) (hpot : ∀ t ∈ Icc s₀ S, ρ t ≤ w t ^ 2 + w' t)
    (hw0 : 0 ≤ w s₀) (hS : v S = 0) :
    ∫ t in s₀..S, ρ t * ‖v t‖ ^ 2 ≤ ∫ t in s₀..S, ‖v' t - (w t : ℂ) * v t‖ ^ 2 := by
  have hu : uIcc s₀ S = Icc s₀ S := uIcc_of_le h
  have hvc : ContinuousOn v (Icc s₀ S) := fun t ht => (hv t ht).continuousAt.continuousWithinAt
  have hwc : ContinuousOn w (Icc s₀ S) := fun t ht => (hw t ht).continuousAt.continuousWithinAt
  set F' : ℝ → ℝ := fun t => w' t * ‖v t‖ ^ 2 + w t * (2 * ⟪v t, v' t⟫_ℝ)
  have hF : ∀ t ∈ uIcc s₀ S, HasDerivAt (fun t => w t * ‖v t‖ ^ 2) (F' t) t := fun t ht => by
    rw [hu] at ht
    exact (hw t ht).mul (hv t ht).norm_sq
  have cF' : ContinuousOn F' (Icc s₀ S) :=
    (hw'.mul (hvc.norm.pow 2)).add (hwc.mul (continuousOn_const.mul (hvc.inner hv')))
  have cR : ContinuousOn (fun t => ‖v' t - (w t : ℂ) * v t‖ ^ 2) (Icc s₀ S) :=
    (hv'.sub ((Complex.continuous_ofReal.comp_continuousOn hwc).mul hvc)).norm.pow 2
  have cL : ContinuousOn (fun t => ρ t * ‖v t‖ ^ 2) (Icc s₀ S) := hρ.mul (hvc.norm.pow 2)
  have hint := integral_eq_sub_of_hasDerivAt hF (intervalIntegrable_of_continuousOn_Icc h cF')
  have hpt : ∀ t ∈ Icc s₀ S, ρ t * ‖v t‖ ^ 2 ≤ ‖v' t - (w t : ℂ) * v t‖ ^ 2 + F' t := by
    intro t ht
    rw [norm_sub_real_mul_sq]
    have h1 := hpot t ht
    have h2 : 0 ≤ ‖v t‖ ^ 2 := sq_nonneg _
    have h3 : 0 ≤ ‖v' t‖ ^ 2 := sq_nonneg _
    simp only [F']
    nlinarith
  have hmono := integral_mono_on h (intervalIntegrable_of_continuousOn_Icc h cL)
    ((intervalIntegrable_of_continuousOn_Icc h cR).add
      (intervalIntegrable_of_continuousOn_Icc h cF')) hpt
  rw [integral_add (intervalIntegrable_of_continuousOn_Icc h cR)
    (intervalIntegrable_of_continuousOn_Icc h cF'), hint, hS] at hmono
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_sub] at hmono
  have : 0 ≤ w s₀ * ‖v s₀‖ ^ 2 := mul_nonneg hw0 (sq_nonneg _)
  linarith

/-- **The decaying-mode inequality**: if `w ≤ −½` on `[s₀, S]` and `v(S) = 0`, then
`∫ |v|² ≤ 2 |v(s₀)|² + 4 ∫ |v' − w v|²`. -/
theorem mode_neg_ge (h : s₀ ≤ S) {w : ℝ → ℝ} (hwc : ContinuousOn w (Icc s₀ S))
    (hneg : ∀ t ∈ Icc s₀ S, w t ≤ -1 / 2)
    (hv : ∀ t ∈ Icc s₀ S, HasDerivAt v (v' t) t) (hv' : ContinuousOn v' (Icc s₀ S))
    (hS : v S = 0) :
    ∫ t in s₀..S, ‖v t‖ ^ 2 ≤
      2 * ‖v s₀‖ ^ 2 + 4 * ∫ t in s₀..S, ‖v' t - (w t : ℂ) * v t‖ ^ 2 := by
  have hu : uIcc s₀ S = Icc s₀ S := uIcc_of_le h
  have hvc : ContinuousOn v (Icc s₀ S) := fun t ht => (hv t ht).continuousAt.continuousWithinAt
  have hF : ∀ t ∈ uIcc s₀ S, HasDerivAt (fun t => ‖v t‖ ^ 2) (2 * ⟪v t, v' t⟫_ℝ) t :=
    fun t ht => by rw [hu] at ht; exact (hv t ht).norm_sq
  have cI : ContinuousOn (fun t => 2 * ⟪v t, v' t⟫_ℝ) (Icc s₀ S) :=
    continuousOn_const.mul (hvc.inner hv')
  have cR : ContinuousOn (fun t => ‖v' t - (w t : ℂ) * v t‖ ^ 2) (Icc s₀ S) :=
    (hv'.sub ((Complex.continuous_ofReal.comp_continuousOn hwc).mul hvc)).norm.pow 2
  have cB : ContinuousOn (fun t => ‖v t‖ ^ 2) (Icc s₀ S) := hvc.norm.pow 2
  have hint := integral_eq_sub_of_hasDerivAt hF (intervalIntegrable_of_continuousOn_Icc h cI)
  rw [hS] at hint
  have hpt : ∀ t ∈ Icc s₀ S, 1 / 2 * ‖v t‖ ^ 2 ≤
      -(2 * ⟪v t, v' t⟫_ℝ) + 2 * ‖v' t - (w t : ℂ) * v t‖ ^ 2 := by
    intro t ht
    set r := v' t - (w t : ℂ) * v t
    have hv'e : v' t = r + (w t : ℂ) * v t := by simp [r]
    have hin : ⟪v t, v' t⟫_ℝ = ⟪v t, r⟫_ℝ + w t * ‖v t‖ ^ 2 := by
      rw [hv'e, inner_add_right, show (w t : ℂ) * v t = w t • v t from
        (Complex.real_smul).symm, inner_smul_right, real_inner_self_eq_norm_sq]
    have hcs : ⟪v t, r⟫_ℝ ≤ ‖v t‖ * ‖r‖ := real_inner_le_norm _ _
    have hw := hneg t ht
    have h0 : 0 ≤ ‖v t‖ ^ 2 := sq_nonneg _
    rw [hin]
    nlinarith [sq_nonneg (‖v t‖ - 2 * ‖r‖), norm_nonneg r, norm_nonneg (v t)]
  have hmono := integral_mono_on h
    ((intervalIntegrable_of_continuousOn_Icc h cB).const_mul (1 / 2))
    ((intervalIntegrable_of_continuousOn_Icc h cI).neg.add
      ((intervalIntegrable_of_continuousOn_Icc h cR).const_mul 2)) hpt
  have eneg : (∫ t in s₀..S, (-fun t => 2 * ⟪v t, v' t⟫_ℝ) t) =
      -∫ t in s₀..S, 2 * ⟪v t, v' t⟫_ℝ := by
    simp only [Pi.neg_apply]; exact intervalIntegral.integral_neg
  rw [integral_add (intervalIntegrable_of_continuousOn_Icc h cI).neg
      ((intervalIntegrable_of_continuousOn_Icc h cR).const_mul 2), eneg,
    hint, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_sub, neg_neg] at hmono
  linarith

end Generic

/-! ### The cap modes -/

/-- `φ'` is smooth: `φ' = (1 − χ(τ))/(τ + 1)`. -/
theorem capPhiD_contDiff {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ ∞ (capPhiD δ) := by
  have e : capPhiD δ = fun s => (1 - capCut (capTau δ s)) / (capTau δ s + 1) :=
    funext (capPhiD_eq hδ)
  have hτ : ContDiff ℝ ∞ (capTau δ) := by
    unfold capTau; fun_prop
  rw [e]
  refine (contDiff_const.sub (capCut_contDiff.comp hτ)).div (hτ.add contDiff_const) fun s => ?_
  linarith [capTau_pos hδ s]

theorem capPhiDD_continuous {δ : ℝ} (hδ : 0 < δ) : Continuous (capPhiDD δ) := by
  have e : capPhiDD δ = deriv (capPhiD δ) :=
    funext fun s => (capPhiD_hasDerivAt hδ s).deriv.symm
  rw [e]
  exact (capPhiD_contDiff hδ).continuous_deriv (by simp)

theorem capPhi_continuous {δ : ℝ} (hδ : 0 < δ) : Continuous (capPhi δ) :=
  continuous_iff_continuousAt.mpr fun s => (capPhi_hasDerivAt hδ s).continuousAt

/-- The twisted weight `w = ν − φ'/2` of the mode `ν`. -/
def capModeW (δ ν : ℝ) (s : ℝ) : ℝ := ν - capPhiD δ s / 2

theorem capModeW_hasDerivAt {δ : ℝ} (hδ : 0 < δ) (ν s : ℝ) :
    HasDerivAt (capModeW δ ν) (-(capPhiDD δ s / 2)) s := by
  have := ((capPhiD_hasDerivAt hδ s).div_const 2).const_sub ν
  simpa [capModeW, neg_div] using this

theorem capModeW_continuous {δ : ℝ} (hδ : 0 < δ) (ν : ℝ) : Continuous (capModeW δ ν) :=
  continuous_iff_continuousAt.mpr fun s => (capModeW_hasDerivAt hδ ν s).continuousAt

section Cap

variable {δ : ℝ} (hδ : 0 < δ) {s₀ S : ℝ} (h : s₀ ≤ S) {v v' : ℝ → ℂ}
  (hv : ∀ t ∈ Icc s₀ S, HasDerivAt v (v' t) t) (hv' : ContinuousOn v' (Icc s₀ S))
  (hS : v S = 0)
include hδ h hv hv' hS

/-- **The cap mode inequality, `ν ≥ ½`**: `(1/16) ∫ e^{2φ} |v|² ≤ ∫ |v' − w v|²`, with no
condition at the inner end `s₀`; the constant is independent of `δ`. -/
theorem capMode_pos_ge {ν : ℝ} (hν : 1 / 2 ≤ ν) :
    ∫ t in s₀..S, 1 / 16 * Real.exp (2 * capPhi δ t) * ‖v t‖ ^ 2 ≤
      ∫ t in s₀..S, ‖v' t - (capModeW δ ν t : ℂ) * v t‖ ^ 2 :=
  mode_weighted_ge h hv hv' (fun t _ => capModeW_hasDerivAt hδ ν t)
    ((capPhiDD_continuous hδ).div_const 2).neg.continuousOn
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (capPhi_continuous hδ)))).continuousOn)
    (fun t _ => by
      have := capPotential_ge hδ hν t
      simp only [capModeW]; linarith)
    (by simp only [capModeW]; linarith [capPhiD_le_one hδ s₀]) hS

/-- **The cap mode inequality, `ν ≤ −½`**:
`∫ e^{2φ} |v|² ≤ 2 |v(s₀)|² + 4 ∫ |v' − w v|²`. -/
theorem capMode_neg_ge {ν : ℝ} (hν : ν ≤ -1 / 2) :
    ∫ t in s₀..S, Real.exp (2 * capPhi δ t) * ‖v t‖ ^ 2 ≤
      2 * ‖v s₀‖ ^ 2 + 4 * ∫ t in s₀..S, ‖v' t - (capModeW δ ν t : ℂ) * v t‖ ^ 2 := by
  have hvc : ContinuousOn v (Icc s₀ S) := fun t ht => (hv t ht).continuousAt.continuousWithinAt
  have hneg := mode_neg_ge h (capModeW_continuous hδ ν).continuousOn
    (fun t _ => by simp only [capModeW]; linarith [capPhiD_nonneg hδ t]) hv hv' hS
  refine le_trans (integral_mono_on h ?_ ?_ fun t _ => ?_) hneg
  · exact intervalIntegrable_of_continuousOn_Icc h
      ((Real.continuous_exp.comp (continuous_const.mul (capPhi_continuous hδ))).continuousOn.mul
        (hvc.norm.pow 2))
  · exact intervalIntegrable_of_continuousOn_Icc h (hvc.norm.pow 2)
  · have := exp_two_capPhi_le_one hδ t
    have : 0 ≤ ‖v t‖ ^ 2 := sq_nonneg _
    nlinarith

end Cap

end ArithCoh.Jorgenson.Gluing.UniformGap
