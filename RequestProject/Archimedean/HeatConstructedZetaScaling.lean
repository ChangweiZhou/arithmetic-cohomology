module

public import RequestProject.Archimedean.ZetaScalingLaw
public import RequestProject.Archimedean.HeatConstructedZetaExpansionIndependence

/-! Scaling for the actual constructed positive-spectrum continuations.
The two spectral controls and two heat expansions are explicit inputs, as is
the relation between eigenvalues. A bijection identifies the positive index
sets. The genuine Dirichlet identity and analytic uniqueness then propagate
the scaling law to zero and yield the derivative shift. No metric anomaly or
geometric realization of a scaled operator is assumed or asserted. -/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace ArithCoh.Archimedean.HeatZetaBridge

variable {ι : Type*} {eigenvalue scaledEigenvalue : ι → ℝ}

def positiveIndexScaleEquiv {c : ℝ} (hc : 0 < c)
    (hscale : ∀ i, scaledEigenvalue i = c * eigenvalue i) :
    PositiveIndex eigenvalue ≃ PositiveIndex scaledEigenvalue := by
  refine Equiv.subtypeEquivRight ?_
  intro i
  rw [hscale i, mul_ne_zero_iff]
  exact ⟨fun hi => ⟨hc.ne', hi⟩, fun hi => hi.2⟩

theorem positiveIndexScaleEquiv_val {c : ℝ} (hc : 0 < c)
    (hscale : ∀ i, scaledEigenvalue i = c * eigenvalue i) (i : PositiveIndex eigenvalue) :
    (positiveIndexScaleEquiv hc hscale i).val = i.val := rfl

theorem constructedZetaContinuation_scaling_of_re_gt_one
    (S : SpectralControl eigenvalue) (T : SpectralControl scaledEigenvalue)
    (E : TwoTermExpansion eigenvalue) (F : TwoTermExpansion scaledEigenvalue)
    {c : ℝ} (hc : 0 < c) (hscale : ∀ i, scaledEigenvalue i = c * eigenvalue i)
    {s : ℂ} (hs : 1 < s.re) :
    (constructedZetaContinuation T F).zeta s =
      (c : ℂ) ^ (-s) * (constructedZetaContinuation S E).zeta s := by
  rw [(constructedZetaContinuation T F).zeta_eq_tsum s hs,
    (constructedZetaContinuation S E).zeta_eq_tsum s hs]
  let e := positiveIndexScaleEquiv hc hscale
  calc
    (∑' i : PositiveIndex scaledEigenvalue, (scaledEigenvalue i.val : ℂ) ^ (-s)) =
        ∑' i : PositiveIndex eigenvalue, (scaledEigenvalue (e i).val : ℂ) ^ (-s) :=
      (e.tsum_eq (fun i : PositiveIndex scaledEigenvalue =>
        (scaledEigenvalue i.val : ℂ) ^ (-s))).symm
    _ = ∑' i : PositiveIndex eigenvalue, ((c * eigenvalue i.val : ℝ) : ℂ) ^ (-s) := by
      apply tsum_congr
      intro i
      rw [show (e i).val = i.val from rfl, hscale i.val]
    _ = (c : ℂ) ^ (-s) * ∑' i : PositiveIndex eigenvalue, (eigenvalue i.val : ℂ) ^ (-s) :=
      ArithCoh.Archimedean.ZetaScaling.scaled_tsum
        (fun i : PositiveIndex eigenvalue => eigenvalue i.val) c hc
        (fun i => S.positive_eigenvalue i) s

theorem constructedZetaContinuation_poleRemoved_scaling
    (S : SpectralControl eigenvalue) (T : SpectralControl scaledEigenvalue)
    (E : TwoTermExpansion eigenvalue) (F : TwoTermExpansion scaledEigenvalue)
    {c : ℝ} (hc : 0 < c) (hscale : ∀ i, scaledEigenvalue i = c * eigenvalue i) :
    EqOn (twoTermMellinZetaPoleRemoved scaledEigenvalue F F.time)
      (fun s => (c : ℂ) ^ (-s) * twoTermMellinZetaPoleRemoved eigenvalue E E.time s)
      {s : ℂ | -min E.exponent F.exponent < s.re} := by
  have hopen : IsOpen {s : ℂ | -min E.exponent F.exponent < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hE : AnalyticOnNhd ℂ (twoTermMellinZetaPoleRemoved eigenvalue E E.time)
      {s : ℂ | -min E.exponent F.exponent < s.re} := by
    intro s hs
    change -min E.exponent F.exponent < s.re at hs
    have hpoint : -E.exponent < s.re :=
      lt_of_le_of_lt (neg_le_neg (min_le_left E.exponent F.exponent)) hs
    exact S.twoTermMellinZetaPoleRemoved_analyticOnNhd E E.time_pos le_rfl s hpoint
  have hF : AnalyticOnNhd ℂ (twoTermMellinZetaPoleRemoved scaledEigenvalue F F.time)
      {s : ℂ | -min E.exponent F.exponent < s.re} := by
    intro s hs
    change -min E.exponent F.exponent < s.re at hs
    have hpoint : -F.exponent < s.re :=
      lt_of_le_of_lt (neg_le_neg (min_le_right E.exponent F.exponent)) hs
    exact T.twoTermMellinZetaPoleRemoved_analyticOnNhd F F.time_pos le_rfl s hpoint
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hq : Differentiable ℂ (fun s : ℂ => (c : ℂ) ^ (-s)) :=
    differentiable_neg.const_cpow (Or.inl hc0)
  have hqA : AnalyticOnNhd ℂ (fun s : ℂ => (c : ℂ) ^ (-s))
      {s : ℂ | -min E.exponent F.exponent < s.re} :=
    hq.differentiableOn.analyticOnNhd hopen
  have hmin : 0 < min E.exponent F.exponent := lt_min E.exponent_pos F.exponent_pos
  have hbase : (2 : ℂ) ∈ {s : ℂ | -min E.exponent F.exponent < s.re} := by
    change -min E.exponent F.exponent < (2 : ℂ).re
    norm_num
    linarith
  have hevent : twoTermMellinZetaPoleRemoved scaledEigenvalue F F.time =ᶠ[𝓝 (2 : ℂ)]
      (fun s => (c : ℂ) ^ (-s) * twoTermMellinZetaPoleRemoved eigenvalue E E.time s) := by
    have hright : IsOpen {s : ℂ | 1 < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hright.mem_nhds (show (2 : ℂ) ∈ {s : ℂ | 1 < s.re} by norm_num)] with s hs
    have hs1 : s ≠ 1 := by
      intro h
      simpa only [h, Complex.one_re, lt_self_iff_false] using hs
    rw [twoTermMellinZetaPoleRemoved_eq F F.time hs1,
      twoTermMellinZetaPoleRemoved_eq E E.time hs1]
    have h := constructedZetaContinuation_scaling_of_re_gt_one S T E F hc hscale hs
    change twoTermMellinZeta scaledEigenvalue F F.time s =
      (c : ℂ) ^ (-s) * twoTermMellinZeta eigenvalue E E.time s at h
    rw [h]
    ring
  exact hF.eqOn_of_preconnected_of_eventuallyEq (hqA.mul hE)
    (convex_halfSpace_re_gt (-min E.exponent F.exponent)).isPreconnected hbase hevent

theorem constructedZetaContinuation_scaling
    (S : SpectralControl eigenvalue) (T : SpectralControl scaledEigenvalue)
    (E : TwoTermExpansion eigenvalue) (F : TwoTermExpansion scaledEigenvalue)
    {c : ℝ} (hc : 0 < c) (hscale : ∀ i, scaledEigenvalue i = c * eigenvalue i)
    {s : ℂ} (hs : -min E.exponent F.exponent < s.re) (hs1 : s ≠ 1) :
    (constructedZetaContinuation T F).zeta s =
      (c : ℂ) ^ (-s) * (constructedZetaContinuation S E).zeta s := by
  have h := constructedZetaContinuation_poleRemoved_scaling S T E F hc hscale hs
  change twoTermMellinZetaPoleRemoved scaledEigenvalue F F.time s =
    (c : ℂ) ^ (-s) * twoTermMellinZetaPoleRemoved eigenvalue E E.time s at h
  rw [twoTermMellinZetaPoleRemoved_eq F F.time hs1,
    twoTermMellinZetaPoleRemoved_eq E E.time hs1] at h
  have h' : (s - 1) * twoTermMellinZeta scaledEigenvalue F F.time s =
      (s - 1) * ((c : ℂ) ^ (-s) * twoTermMellinZeta eigenvalue E E.time s) := by
    calc
      _ = (c : ℂ) ^ (-s) * ((s - 1) * twoTermMellinZeta eigenvalue E E.time s) := h
      _ = _ := by ring
  exact mul_left_cancel₀ (sub_ne_zero.mpr hs1) h'

theorem constructedZetaContinuation_scaling_eventuallyEq_zero
    (S : SpectralControl eigenvalue) (T : SpectralControl scaledEigenvalue)
    (E : TwoTermExpansion eigenvalue) (F : TwoTermExpansion scaledEigenvalue)
    {c : ℝ} (hc : 0 < c) (hscale : ∀ i, scaledEigenvalue i = c * eigenvalue i) :
    (constructedZetaContinuation T F).zeta =ᶠ[𝓝 (0 : ℂ)]
      (fun s => (c : ℂ) ^ (-s) * (constructedZetaContinuation S E).zeta s) := by
  let U : Set ℂ := {s : ℂ | -min E.exponent F.exponent < s.re} \ {1}
  have hhalf : IsOpen {s : ℂ | -min E.exponent F.exponent < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hopen : IsOpen U :=
    hhalf.inter (isClosed_singleton : IsClosed ({(1 : ℂ)} : Set ℂ)).isOpen_compl
  have h0 : (0 : ℂ) ∈ U := by
    constructor
    · simpa only [mem_setOf_eq, Complex.zero_re, neg_lt_zero] using
        lt_min E.exponent_pos F.exponent_pos
    · simp
  filter_upwards [hopen.mem_nhds h0] with s hs
  exact constructedZetaContinuation_scaling S T E F hc hscale hs.1
    (by simpa only [mem_singleton_iff] using hs.2)

theorem constructedZetaContinuation_scaling_deriv_zero
    (S : SpectralControl eigenvalue) (T : SpectralControl scaledEigenvalue)
    (E : TwoTermExpansion eigenvalue) (F : TwoTermExpansion scaledEigenvalue)
    {c : ℝ} (hc : 0 < c) (hscale : ∀ i, scaledEigenvalue i = c * eigenvalue i) :
    deriv (constructedZetaContinuation T F).zeta 0 =
      deriv (constructedZetaContinuation S E).zeta 0 -
        (Real.log c : ℂ) * (constructedZetaContinuation S E).zeta 0 := by
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hq : HasDerivAt (fun s : ℂ => (c : ℂ) ^ (-s)) (-(Real.log c : ℂ)) 0 := by
    have hn : HasDerivAt (fun s : ℂ => -s) (-1) 0 := (hasDerivAt_id (0 : ℂ)).neg
    simpa only [neg_zero, Complex.cpow_zero, one_mul, mul_neg_one,
      ← Complex.ofReal_log hc.le] using hn.const_cpow (Or.inl hc0)
  have hz := (constructedZetaContinuation S E).differentiable_zero.hasDerivAt
  have hp := (hq.mul hz).congr_of_eventuallyEq
    (constructedZetaContinuation_scaling_eventuallyEq_zero S T E F hc hscale)
  have he : -(Real.log c : ℂ) * (constructedZetaContinuation S E).zeta 0 +
      (c : ℂ) ^ (-(0 : ℂ)) * deriv (constructedZetaContinuation S E).zeta 0 =
      deriv (constructedZetaContinuation S E).zeta 0 -
        (Real.log c : ℂ) * (constructedZetaContinuation S E).zeta 0 := by
    simp only [neg_zero, Complex.cpow_zero, one_mul]
    ring
  rw [he] at hp
  exact hp.deriv

theorem constructedZetaContinuation_scaling_deriv_zero_expansion
    (S : SpectralControl eigenvalue) (T : SpectralControl scaledEigenvalue)
    (E : TwoTermExpansion eigenvalue) (F : TwoTermExpansion scaledEigenvalue)
    {c : ℝ} (hc : 0 < c) (hscale : ∀ i, scaledEigenvalue i = c * eigenvalue i) :
    deriv (constructedZetaContinuation T F).zeta 0 =
      deriv (constructedZetaContinuation S E).zeta 0 -
        (Real.log c : ℂ) * ((E.constantTerm - (Nat.card (ZeroIndex eigenvalue) : ℝ)) : ℂ) := by
  rw [constructedZetaContinuation_scaling_deriv_zero S T E F hc hscale,
    (constructedZetaContinuation S E).zero_value]

end ArithCoh.Archimedean.HeatZetaBridge
