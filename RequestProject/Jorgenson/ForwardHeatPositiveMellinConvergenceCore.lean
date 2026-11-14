module

public import RequestProject.Jorgenson.ForwardHeatPositiveFunctionIdentityCore
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Tactic.Ring

/-! Exact original positive-heat Mellin-convergence prefix.
Actual spectral control supplies the small-time O(t^-1) bound and positive-gap decay.
No inverse-power summability or two-term expansion is assumed or restored here. -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardHeatZeta

variable {ι : Type*} {eigenvalue : ι → ℝ}

theorem SpectralControl.exists_positive_heat_decay (S : SpectralControl eigenvalue) :
    ∃ gap > 0, ∀ t : ℝ, 1 ≤ t →
      (∑' i : PositiveIndex eigenvalue, Real.exp (-t * eigenvalue i.val)) ≤
        Real.exp (-(t-1)*gap) *
          (∑' i : PositiveIndex eigenvalue, Real.exp (-eigenvalue i.val)) := by
  obtain ⟨gap,hgap,hbound⟩ := S.exists_positive_gap
  refine ⟨gap,hgap,fun t ht => ?_⟩
  simpa only [neg_mul,one_mul] using S.positive_heat_decay hbound (by norm_num : (0 : ℝ) < 1) ht

theorem SpectralControl.positiveHeatFunction_continuousOn (S : SpectralControl eigenvalue) :
    ContinuousOn (positiveHeatFunction eigenvalue) (Ioi 0) := by
  have h : ContinuousOn
      (fun t => spectralTrace eigenvalue t - (Nat.card (ZeroIndex eigenvalue) : ℝ)) (Ioi 0) :=
    S.trace_continuousOn.sub continuousOn_const
  exact Complex.continuous_ofReal.comp_continuousOn h

theorem SpectralControl.positiveHeatFunction_isBigO_zero
    (S : SpectralControl eigenvalue) :
    positiveHeatFunction eigenvalue =O[𝓝[>] 0] (fun t : ℝ => t ^ (-1 : ℝ)) := by
  apply isBigO_iff.mpr
  refine ⟨S.growth, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds S.time_pos)] with t ht httime
  rw [S.positiveHeatFunction_eq ht, Complex.norm_real,
    Real.norm_of_nonneg (tsum_nonneg fun _ => (Real.exp_pos _).le),
    Real.rpow_neg_one, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  calc
    (∑' i : PositiveIndex eigenvalue, Real.exp (-t * eigenvalue i.val))
        ≤ spectralTrace eigenvalue t := by
          rw [S.trace_eq_zeroModes_add_positive ht]
          exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    _ ≤ S.growth / t := S.trace_le t ht httime.le
    _ = S.growth * t⁻¹ := div_eq_mul_inv _ _

theorem SpectralControl.positiveHeatFunction_isBigO_exp
    (S : SpectralControl eigenvalue) :
    ∃ gap > 0, positiveHeatFunction eigenvalue =O[atTop]
      (fun t : ℝ => Real.exp (-gap * t)) := by
  obtain ⟨gap, hgap, hdecay⟩ := S.exists_positive_heat_decay
  let q : ℝ := ∑' i : PositiveIndex eigenvalue, Real.exp (-eigenvalue i.val)
  refine ⟨gap, hgap, isBigO_iff.mpr ⟨Real.exp gap * q, ?_⟩⟩
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hpos : 0 < t := zero_lt_one.trans_le ht
  rw [S.positiveHeatFunction_eq hpos, Complex.norm_real,
    Real.norm_of_nonneg (tsum_nonneg fun _ => (Real.exp_pos _).le),
    Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    _ ≤ Real.exp (-(t - 1) * gap) * q := hdecay t ht
    _ = (Real.exp gap * q) * Real.exp (-gap * t) := by
      rw [show -(t - 1) * gap = gap + (-gap * t) by ring, Real.exp_add]
      ring

theorem SpectralControl.positiveHeatFunction_mellinConvergent
    (S : SpectralControl eigenvalue) {s : ℂ} (hs : 1 < s.re) :
    MellinConvergent (positiveHeatFunction eigenvalue) s := by
  obtain ⟨gap, hgap, htop⟩ := S.positiveHeatFunction_isBigO_exp
  exact mellinConvergent_of_isBigO_rpow_exp (b := 1) hgap
    (S.positiveHeatFunction_continuousOn.locallyIntegrableOn measurableSet_Ioi)
    htop S.positiveHeatFunction_isBigO_zero hs

end ArithCoh.Jorgenson.ForwardHeatZeta
