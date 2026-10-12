module

public import RequestProject.Jorgenson.ForwardHeatSpectralGap
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Normed.Group.FunctionSeries

public import Mathlib.Tactic.Ring

/-! The genuine regularized heat function for a two-term expansion.
Only the positive spectrum remains after subtracting the finite zero modes.
The finite cutoff is retained explicitly. Spectral control and the positive
gap give local integrability and exponential decay, while the given positive
power remainder gives holomorphy of its Mellin transform across zero. -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardHeatZeta

variable {ι : Type*} {eigenvalue : ι → ℝ}

def positiveHeatFunction (eigenvalue : ι → ℝ) (t : ℝ) : ℂ :=
  Complex.ofReal (spectralTrace eigenvalue t - (Nat.card (ZeroIndex eigenvalue) : ℝ))

theorem SpectralControl.positiveHeatFunction_eq (S : SpectralControl eigenvalue)
    {t : ℝ} (ht : 0 < t) :
    positiveHeatFunction eigenvalue t =
      ((∑' i : PositiveIndex eigenvalue, Real.exp (-t * eigenvalue i.val)) : ℝ) := by
  have h : spectralTrace eigenvalue t - (Nat.card (ZeroIndex eigenvalue) : ℝ) =
      ∑' i : PositiveIndex eigenvalue, Real.exp (-t * eigenvalue i.val) := by
    rw [S.trace_eq_zeroModes_add_positive ht]
    ring
  exact congrArg Complex.ofReal h

theorem SpectralControl.trace_continuousOn (S : SpectralControl eigenvalue) :
    ContinuousOn (spectralTrace eigenvalue) (Ioi 0) := by
  intro t ht
  have hc : ContinuousOn (spectralTrace eigenvalue) (Ici (t / 2)) := by
    apply continuousOn_tsum (fun i => (show Continuous (fun u : ℝ => Real.exp (-u * eigenvalue i))
      from by fun_prop).continuousOn) (S.heat_summable (t / 2) (half_pos ht))
    intro i u hu
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg hu) (S.eigenvalue_nonneg i)
  exact (hc.continuousAt (Ici_mem_nhds (half_lt_self ht))).continuousWithinAt

theorem SpectralControl.positiveHeatFunction_continuousOn (S : SpectralControl eigenvalue) :
    ContinuousOn (positiveHeatFunction eigenvalue) (Ioi 0) := by
  have h : ContinuousOn
      (fun t => spectralTrace eigenvalue t - (Nat.card (ZeroIndex eigenvalue) : ℝ)) (Ioi 0) :=
    S.trace_continuousOn.sub continuousOn_const
  exact Complex.continuous_ofReal.comp_continuousOn h

def twoTermHeatRemainder (eigenvalue : ι → ℝ) (E : TwoTermExpansion eigenvalue)
    (a : ℝ) (t : ℝ) : ℂ :=
  positiveHeatFunction eigenvalue t - (Ioc 0 a).indicator
    (fun u : ℝ => Complex.ofReal (E.leading / u + E.constantTerm - (Nat.card (ZeroIndex eigenvalue) : ℝ))) t

private theorem locallyIntegrableOn_indicator
    {f : ℝ → ℂ} {s k : Set ℝ} (hf : LocallyIntegrableOn f s) (hk : MeasurableSet k) :
    LocallyIntegrableOn (k.indicator f) s := by
  intro x hx
  obtain ⟨u, hu, hi⟩ := hf x hx
  exact ⟨u, hu, hi.indicator hk⟩

theorem SpectralControl.twoTermHeatRemainder_locallyIntegrableOn
    (S : SpectralControl eigenvalue) (E : TwoTermExpansion eigenvalue) (a : ℝ) :
    LocallyIntegrableOn (twoTermHeatRemainder eigenvalue E a) (Ioi 0) := by
  have hp : LocallyIntegrableOn (positiveHeatFunction eigenvalue) (Ioi 0) :=
    S.positiveHeatFunction_continuousOn.locallyIntegrableOn measurableSet_Ioi
  have hc : ContinuousOn
      (fun u : ℝ => Complex.ofReal (E.leading / u + E.constantTerm - (Nat.card (ZeroIndex eigenvalue) : ℝ)))
      (Ioi 0) := by
    change ContinuousOn (Complex.ofReal ∘
      (fun u : ℝ => E.leading / u + E.constantTerm - (Nat.card (ZeroIndex eigenvalue) : ℝ))) (Ioi 0)
    apply Complex.continuous_ofReal.comp_continuousOn
    exact ((continuousOn_const.div continuousOn_id (fun u hu => ne_of_gt hu)).add
      continuousOn_const).sub continuousOn_const
  exact hp.sub (locallyIntegrableOn_indicator
    (hc.locallyIntegrableOn measurableSet_Ioi) measurableSet_Ioc)

theorem twoTermHeatRemainder_norm_le (E : TwoTermExpansion eigenvalue)
    {a t : ℝ} (haE : a ≤ E.time) (ht : 0 < t) (hta : t ≤ a) :
    ‖twoTermHeatRemainder eigenvalue E a t‖ ≤ E.errorConstant * t ^ E.exponent := by
  have h : twoTermHeatRemainder eigenvalue E a t =
      Complex.ofReal (spectralTrace eigenvalue t - E.leading / t - E.constantTerm) := by
    rw [twoTermHeatRemainder, indicator_of_mem (show t ∈ Ioc 0 a from ⟨ht, hta⟩),
      positiveHeatFunction, ← Complex.ofReal_sub]
    congr 1
    ring
  rw [h, Complex.norm_real, Real.norm_eq_abs]
  exact E.remainder t ht (hta.trans haE)

theorem twoTermHeatRemainder_isBigO_zero (E : TwoTermExpansion eigenvalue)
    {a : ℝ} (ha : 0 < a) (haE : a ≤ E.time) :
    twoTermHeatRemainder eigenvalue E a =O[𝓝[>] 0] (fun t : ℝ => t ^ E.exponent) := by
  apply isBigO_iff.mpr
  refine ⟨E.errorConstant, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ha)] with t ht hta
  have hn : ‖t ^ E.exponent‖ = t ^ E.exponent :=
    Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)
  rw [hn]
  exact twoTermHeatRemainder_norm_le E haE ht hta.le

theorem SpectralControl.twoTermHeatRemainder_isBigO_exp
    (S : SpectralControl eigenvalue) (E : TwoTermExpansion eigenvalue) (a : ℝ) :
    ∃ gap > 0, twoTermHeatRemainder eigenvalue E a =O[atTop]
      (fun t : ℝ => Real.exp (-gap * t)) := by
  obtain ⟨gap, hgap, hdecay⟩ := S.exists_positive_heat_decay
  let q : ℝ := ∑' i : PositiveIndex eigenvalue, Real.exp (-eigenvalue i.val)
  refine ⟨gap, hgap, isBigO_iff.mpr ⟨Real.exp gap * q, ?_⟩⟩
  filter_upwards [eventually_ge_atTop 1, eventually_gt_atTop a] with t ht hta
  have hpos : 0 < t := zero_lt_one.trans_le ht
  have hcut : t ∉ Ioc 0 a := fun h => (not_le_of_gt hta) h.2
  rw [twoTermHeatRemainder, indicator_of_notMem hcut, sub_zero,
    S.positiveHeatFunction_eq hpos, Complex.norm_real,
    Real.norm_of_nonneg (tsum_nonneg fun _ => (Real.exp_pos _).le),
    Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    _ ≤ Real.exp (-(t - 1) * gap) * q := hdecay t ht
    _ = (Real.exp gap * q) * Real.exp (-gap * t) := by
      rw [show -(t - 1) * gap = gap + (-gap * t) by ring, Real.exp_add]
      ring

theorem SpectralControl.twoTermHeatRemainder_mellinConvergent
    (S : SpectralControl eigenvalue) (E : TwoTermExpansion eigenvalue)
    {a : ℝ} (ha : 0 < a) (haE : a ≤ E.time) {s : ℂ} (hs : -E.exponent < s.re) :
    MellinConvergent (twoTermHeatRemainder eigenvalue E a) s := by
  obtain ⟨gap, hgap, htop⟩ := S.twoTermHeatRemainder_isBigO_exp E a
  exact mellinConvergent_of_isBigO_rpow_exp (b := -E.exponent) hgap
    (S.twoTermHeatRemainder_locallyIntegrableOn E a) htop
    (by simpa only [neg_neg] using twoTermHeatRemainder_isBigO_zero E ha haE) hs

theorem SpectralControl.twoTermHeatRemainder_mellin_differentiableAt
    (S : SpectralControl eigenvalue) (E : TwoTermExpansion eigenvalue)
    {a : ℝ} (ha : 0 < a) (haE : a ≤ E.time) {s : ℂ} (hs : -E.exponent < s.re) :
    DifferentiableAt ℂ (mellin (twoTermHeatRemainder eigenvalue E a)) s := by
  obtain ⟨gap, hgap, htop⟩ := S.twoTermHeatRemainder_isBigO_exp E a
  exact mellin_differentiableAt_of_isBigO_rpow_exp (b := -E.exponent) hgap
    (S.twoTermHeatRemainder_locallyIntegrableOn E a) htop
    (by simpa only [neg_neg] using twoTermHeatRemainder_isBigO_zero E ha haE) hs

end ArithCoh.Jorgenson.ForwardHeatZeta
