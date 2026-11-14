module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking0Analytic

/-!
# The exact B-period of the Tate fibre along Codex's crossing chain

For every parameter `τ` and crossing radius `r ∈ (1/4, 1)`, the period of the flat form
`dζ = du/(2πi u)` (`tDZ τ`) along Codex's crossing chain `(p1CrossingArc r).chartChain` of the
Tate fibre `Fiber tateBase τ` is **exactly** `τ′ = (Log τ − log 4)/(2πi)` (`tatePeriod τ`):

* exterior radial segment `z = 2/r → r/2` (chart `inl tateNref`, `u = 2z`):
  `(1/2πi)(log(r/2) − log(2/r))` (`period_tDZ_radial`);
* neck segment `neckCrossing τ r` (chart `inr ()`, `u = z₁`):
  `(1/2πi) crossingLog τ r = (1/2πi)(Log τ − 2 log r)` (`period_tDZ_neck`);
* **`crossing_integral_tDZ`**: the sum is `tatePeriod τ`.
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing
open ArithCoh.Jorgenson.Degeneration.FibreMarking

variable (τ : Parameter)

/-- In the reference exterior chart the multiplicative coordinate is `u = 2z`. -/
theorem tU_Nref_eventually {z : ℂ} (hz : z ∈ ((tFib τ).chart (Sum.inl tateNref)).target) :
    tU τ (Sum.inl tateNref) =ᶠ[𝓝 z] fun w => 2 * w := by
  filter_upwards [((tFib τ).chart (Sum.inl tateNref)).open_target.mem_nhds hz] with w hw
  change 2 * ((tFib τ).chart (Sum.inl tateNref)) (((tFib τ).chart (Sum.inl tateNref)).symm w) = _
  rw [((tFib τ).chart (Sum.inl tateNref)).right_inv hw]

theorem tDZCoeff_Nref {z : ℂ} (hz : z ∈ ((tFib τ).chart (Sum.inl tateNref)).target) :
    tDZCoeff τ (Sum.inl tateNref) z = 1 / (2 * π * Complex.I * z) := by
  have h := tU_Nref_eventually τ hz
  rw [tDZCoeff, h.deriv_eq, h.eq_of_nhds]
  have hd : deriv (fun w : ℂ => 2 * w) z = 2 := by
    simpa using ((hasDerivAt_id z).const_mul (2 : ℂ)).deriv
  rw [hd]
  have hz0 : z ≠ 0 := by
    have := tU_ne_zero τ (Sum.inl tateNref) hz
    rw [h.eq_of_nhds] at this
    exact right_ne_zero_of_mul this
  have hc : (2 * π * Complex.I : ℂ) ≠ 0 := two_pi_I_ne_zero
  field_simp

theorem tDZCoeff_neck (z : ℂ) :
    tDZCoeff τ (Sum.inr ()) z = 1 / (2 * π * Complex.I * z) := by
  rw [tDZCoeff]
  change deriv (fun w : ℂ => w) z / _ = _
  rw [deriv_id'']
  rfl

/-! ### The two segments -/

section Segments

variable (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1)

include hr in
theorem radialSeg_re_pos {t : ℝ} (ht : t ∈ uIcc (0 : ℝ) 1) : 0 < 2 / r + t * v0 r := by
  rw [uIcc_of_le zero_le_one] at ht
  have hr0 : 0 < r := by linarith
  have h1 : 0 < r / 2 := by positivity
  have h2 : 0 < 2 / r := by positivity
  have : 2 / r + t * v0 r = (1 - t) * (2 / r) + t * (r / 2) := by unfold v0; ring
  rw [this]
  rcases ht with ⟨h0, h1'⟩
  rcases eq_or_lt_of_le h0 with h | h
  · subst h; simpa using h2
  · nlinarith

include hr hr1 in
/-- **The exterior radial segment**: `∫ dζ = (log(r/2) − log(2/r))/(2πi)`. -/
theorem period_tDZ_radial :
    period (ArithCoh.Theta.holFormToDifferential _ (tDZ τ)) (Sum.inl tateNref) (radialSeg r) =
      ((Real.log (r / 2) - Real.log (2 / r) : ℝ) : ℂ) / (2 * π * Complex.I) := by
  set c : ℂ := 2 * π * Complex.I
  have hc : c ≠ 0 := two_pi_I_ne_zero
  have hmem : ∀ t ∈ uIcc (0 : ℝ) 1,
      radialSeg r t ∈ ((tFib τ).chart (Sum.inl tateNref)).target :=
    fun t ht => (p1CrossingChain r hr hr1).mem 0 ht
  have hcongr : ∀ t ∈ uIcc (0 : ℝ) 1,
      deriv (radialSeg r) t • ArithCoh.Jorgenson.Degeneration.Differentials.coefficient
        (ArithCoh.Theta.holFormToDifferential _ (tDZ τ)) (Sum.inl tateNref) (radialSeg r t) =
      (((v0 r / (2 / r + t * v0 r)) : ℝ) : ℂ) / c := by
    intro t ht
    rw [ArithCoh.Theta.coefficient_holFormToDifferential, tDZ_apply τ (hmem t ht),
      tDZCoeff_Nref τ (hmem t ht), (radialSeg_hasDerivAt r t).deriv, smul_eq_mul]
    have hp := radialSeg_re_pos r hr ht
    have hne : ((2 / r + t * v0 r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have hseg : radialSeg r t = ((2 / r + t * v0 r : ℝ) : ℂ) := by
      unfold radialSeg v0; congr 1
    rw [hseg]
    push_cast
    push_cast at hne
    field_simp
    simp only [c]
    ring
  unfold period
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => ((Real.log (2 / r + t * v0 r) : ℝ) : ℂ) / c)
        ((((v0 r / (2 / r + t * v0 r)) : ℝ) : ℂ) / c) t := by
    intro t ht
    have hp := radialSeg_re_pos r hr ht
    have h1 : HasDerivAt (fun t : ℝ => 2 / r + t * v0 r) (v0 r) t := by
      simpa using ((hasDerivAt_id t).mul_const (v0 r)).const_add (2 / r)
    have h2 := (h1.log hp.ne').ofReal_comp.div_const c
    simpa using h2
  have hint : IntervalIntegrable (fun t : ℝ => (((v0 r / (2 / r + t * v0 r)) : ℝ) : ℂ) / c)
      volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div_const ?_ c
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    refine continuousOn_const.div (by fun_prop) fun t ht => (radialSeg_re_pos r hr ht).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have e1 : 2 / r + 1 * v0 r = r / 2 := by unfold v0; ring
  have e0 : 2 / r + 0 * v0 r = 2 / r := by ring
  simp only [e1, e0]
  push_cast
  ring

include hr hr1 in
/-- **The neck segment**: `∫ dζ = crossingLog τ r / (2πi)`. -/
theorem period_tDZ_neck :
    period (ArithCoh.Theta.holFormToDifferential _ (tDZ τ)) (Sum.inr ()) (neckCrossing τ r) =
      crossingLog τ r / (2 * π * Complex.I) := by
  set c : ℂ := 2 * π * Complex.I
  have hr0 : 0 < r := by linarith
  have hτr : ‖τ.value‖ < r := by linarith [τ.small]
  have hmem : ∀ t ∈ uIcc (0 : ℝ) 1, neckCrossing τ r t ∈ ((tFib τ).chart (Sum.inr ())).target := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    change neckCrossing τ r t ∈ (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).target
    rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    exact neckCrossing_mem τ r hr0 hr1 hτr ht
  have hcongr : ∀ t ∈ uIcc (0 : ℝ) 1,
      deriv (neckCrossing τ r) t • ArithCoh.Jorgenson.Degeneration.Differentials.coefficient
        (ArithCoh.Theta.holFormToDifferential _ (tDZ τ)) (Sum.inr ()) (neckCrossing τ r t) =
      ((1 / c) / neckCrossing τ r t) * deriv (neckCrossing τ r) t := by
    intro t ht
    rw [ArithCoh.Theta.coefficient_holFormToDifferential, tDZ_apply τ (hmem t ht),
      tDZCoeff_neck, smul_eq_mul]
    have := neckCrossing_ne_zero τ r t
    have hc : c ≠ 0 := two_pi_I_ne_zero
    field_simp
    simp only [c]
    ring
  unfold period
  rw [intervalIntegral.integral_congr hcongr, neckCrossing_logarithmic_period]
  ring

include hr hr1 in
/-- **The exact B-period of the Tate fibre**: the period of `dζ` along Codex's crossing chain is
`τ′ = tatePeriod τ` (no integer ambiguity). -/
theorem crossing_integral_tDZ :
    ((p1CrossingArc r hr hr1).chartChain tateBase τ tateP1Atlas tateP1_hcharts
        (tateP1_he₁ ▸ tateP1_hcharts tateE1) (tateP1_he₂ ▸ tateP1_hcharts tateE2)).integral
      (ArithCoh.Theta.holFormToDifferential _ (tDZ τ)) = tatePeriod τ := by
  have hr0 : 0 < r := by linarith
  rw [CrossingArc.chartChain_integral, period_tDZ_neck τ r hr hr1]
  have hext : (exteriorChartChain τ tateP1_hcharts (tateP1_he₁ ▸ tateP1_hcharts tateE1)
      (tateP1_he₂ ▸ tateP1_hcharts tateE2) (p1CrossingArc r hr hr1).chain).integral
        (ArithCoh.Theta.holFormToDifferential _ (tDZ τ)) =
      period (ArithCoh.Theta.holFormToDifferential _ (tDZ τ)) (Sum.inl tateNref)
        (radialSeg r) := by
    unfold ChartChain.integral
    exact Fin.sum_univ_one _
  rw [hext, period_tDZ_radial τ r hr hr1, tatePeriod, crossingLog]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  rw [Real.log_div hr0.ne' two_ne_zero, Real.log_div two_ne_zero hr0.ne', h4]
  have hc : (2 * π * Complex.I : ℂ) ≠ 0 := two_pi_I_ne_zero
  field_simp
  push_cast
  ring

/-! ### The Fay B-period of the member-0 fibres of pair 0 -/

include hr hr1 in
/-- **The new B-period of the genus-1 fibres of `pairZeroN₀` is exactly `τ′`.** The normalized
Fay form `N.form n (inr ())` is `dζ` (every holomorphic form is `c · dζ`, and the A-period along the
core is `1`), and its crossing period is `tatePeriod` (`crossing_integral_tDZ`). -/
theorem pairZeroN₀_bPeriod_inr (n : ℕ) :
    pairZeroN₀.bPeriodMatrix (pairZeroP₀ r hr hr1) tateP1_hcharts
        (tateP1_he₁ ▸ tateP1_hcharts tateE1) (tateP1_he₂ ▸ tateP1_hcharts tateE2) n
        (Sum.inr ()) (Sum.inr ()) = tatePeriod (pairZeroN₀.parameter n) := by
  set τ := pairZeroN₀.parameter n
  set ω := pairZeroN₀.form tateP1_hcharts (tateP1_he₁ ▸ tateP1_hcharts tateE1)
    (tateP1_he₂ ▸ tateP1_hcharts tateE2) n (Sum.inr ())
  set C := (p1CrossingArc r hr hr1).chartChain tateBase τ tateP1Atlas tateP1_hcharts
    (tateP1_he₁ ▸ tateP1_hcharts tateE1) (tateP1_he₂ ▸ tateP1_hcharts tateE2)
  set g : ArithCoh.Theta.holForms (tFib τ) := ArithCoh.Theta.differentialToHolForm _ ω
  have h1 : pairZeroN₀.bPeriodMatrix (pairZeroP₀ r hr hr1) tateP1_hcharts
        (tateP1_he₁ ▸ tateP1_hcharts tateE1) (tateP1_he₂ ▸ tateP1_hcharts tateE2) n
        (Sum.inr ()) (Sum.inr ()) = C.integral ω := rfl
  have hA : tFormConst τ g = 1 := by
    rw [← tCore_apply τ g, ArithCoh.Theta.chainIntegral_differentialToHolForm]
    have := pairZeroN₀.core_a_period tateP1_hcharts (tateP1_he₁ ▸ tateP1_hcharts tateE1)
      (tateP1_he₂ ▸ tateP1_hcharts tateE2) n (Sum.inr ())
    rw [if_pos rfl] at this
    exact this
  rw [h1, ← ArithCoh.Theta.chartChainIntegral_differentialToHolForm]
  change ArithCoh.Theta.chartChainIntegral (tFib τ) C g = _
  rw [tFib_holForm_eq_smul τ g, map_smul, hA, one_smul]
  exact crossing_integral_tDZ τ r hr hr1

end Segments

end ArithCoh.Jorgenson.Degeneration.PairZero
