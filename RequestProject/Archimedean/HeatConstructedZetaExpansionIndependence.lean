module

public import RequestProject.Archimedean.HeatTwoTermZetaCutoffIndependence

/-! The constructed zeta depends on the spectrum, not on the chosen
positive-power two-term expansion or its finite cutoff. The common positive
heat Mellin transform gives equality near 2. Analytic uniqueness for the
explicit pole-removed functions extends this to the common half-plane,
and hence to the derivatives at zero. -/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace ArithCoh.Archimedean.HeatZetaBridge

variable {ι : Type*} {eigenvalue : ι → ℝ}

theorem SpectralControl.twoTermMellinZetaPoleRemoved_expansion_independent
    (S : SpectralControl eigenvalue) (E₁ E₂ : TwoTermExpansion eigenvalue)
    {a b : ℝ} (ha : 0 < a) (haE : a ≤ E₁.time) (hb : 0 < b) (hbE : b ≤ E₂.time) :
    EqOn (twoTermMellinZetaPoleRemoved eigenvalue E₁ a)
      (twoTermMellinZetaPoleRemoved eigenvalue E₂ b)
      {s : ℂ | -min E₁.exponent E₂.exponent < s.re} := by
  have h₁ : AnalyticOnNhd ℂ (twoTermMellinZetaPoleRemoved eigenvalue E₁ a)
      {s : ℂ | -min E₁.exponent E₂.exponent < s.re} := by
    intro s hs
    change -min E₁.exponent E₂.exponent < s.re at hs
    have hpoint : -E₁.exponent < s.re :=
      lt_of_le_of_lt (neg_le_neg (min_le_left E₁.exponent E₂.exponent)) hs
    exact S.twoTermMellinZetaPoleRemoved_analyticOnNhd E₁ ha haE s hpoint
  have h₂ : AnalyticOnNhd ℂ (twoTermMellinZetaPoleRemoved eigenvalue E₂ b)
      {s : ℂ | -min E₁.exponent E₂.exponent < s.re} := by
    intro s hs
    change -min E₁.exponent E₂.exponent < s.re at hs
    have hpoint : -E₂.exponent < s.re :=
      lt_of_le_of_lt (neg_le_neg (min_le_right E₁.exponent E₂.exponent)) hs
    exact S.twoTermMellinZetaPoleRemoved_analyticOnNhd E₂ hb hbE s hpoint
  have hmin : 0 < min E₁.exponent E₂.exponent :=
    lt_min E₁.exponent_pos E₂.exponent_pos
  have hbase : (2 : ℂ) ∈ {s : ℂ | -min E₁.exponent E₂.exponent < s.re} := by
    change -min E₁.exponent E₂.exponent < (2 : ℂ).re
    norm_num
    linarith
  have hevent : twoTermMellinZetaPoleRemoved eigenvalue E₁ a =ᶠ[𝓝 (2 : ℂ)]
      twoTermMellinZetaPoleRemoved eigenvalue E₂ b := by
    have hopen : IsOpen {s : ℂ | 1 < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hn : ∀ᶠ s : ℂ in 𝓝 (2 : ℂ), 1 < s.re := hopen.mem_nhds (by norm_num)
    filter_upwards [hn] with s hs
    have hs1 : s ≠ 1 := by
      intro h
      simpa only [h, Complex.one_re, lt_self_iff_false] using hs
    rw [twoTermMellinZetaPoleRemoved_eq E₁ a hs1,
      twoTermMellinZetaPoleRemoved_eq E₂ b hs1,
      S.twoTermMellinZeta_eq_positiveHeatMellin E₁ ha haE hs,
      S.twoTermMellinZeta_eq_positiveHeatMellin E₂ hb hbE hs]
  exact h₁.eqOn_of_preconnected_of_eventuallyEq h₂
    (convex_halfSpace_re_gt (-min E₁.exponent E₂.exponent)).isPreconnected hbase hevent

theorem SpectralControl.twoTermMellinZeta_expansion_independent
    (S : SpectralControl eigenvalue) (E₁ E₂ : TwoTermExpansion eigenvalue)
    {a b : ℝ} (ha : 0 < a) (haE : a ≤ E₁.time) (hb : 0 < b) (hbE : b ≤ E₂.time)
    {s : ℂ} (hs : -min E₁.exponent E₂.exponent < s.re) (hs1 : s ≠ 1) :
    twoTermMellinZeta eigenvalue E₁ a s = twoTermMellinZeta eigenvalue E₂ b s := by
  have h := S.twoTermMellinZetaPoleRemoved_expansion_independent E₁ E₂ ha haE hb hbE hs
  rw [twoTermMellinZetaPoleRemoved_eq E₁ a hs1,
    twoTermMellinZetaPoleRemoved_eq E₂ b hs1] at h
  exact mul_left_cancel₀ (sub_ne_zero.mpr hs1) h

theorem constructedZetaContinuation_eq_of_expansion
    (S : SpectralControl eigenvalue) (E₁ E₂ : TwoTermExpansion eigenvalue)
    {s : ℂ} (hs : -min E₁.exponent E₂.exponent < s.re) (hs1 : s ≠ 1) :
    (constructedZetaContinuation S E₁).zeta s = (constructedZetaContinuation S E₂).zeta s :=
  S.twoTermMellinZeta_expansion_independent E₁ E₂
    E₁.time_pos le_rfl E₂.time_pos le_rfl hs hs1

theorem constructedZetaContinuation_eventuallyEq_zero_of_expansion
    (S : SpectralControl eigenvalue) (E₁ E₂ : TwoTermExpansion eigenvalue) :
    (constructedZetaContinuation S E₁).zeta =ᶠ[𝓝 (0 : ℂ)]
      (constructedZetaContinuation S E₂).zeta := by
  let U : Set ℂ := {s : ℂ | -min E₁.exponent E₂.exponent < s.re} \ {1}
  have hhalf : IsOpen {s : ℂ | -min E₁.exponent E₂.exponent < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hopen : IsOpen U :=
    hhalf.inter (isClosed_singleton : IsClosed ({(1 : ℂ)} : Set ℂ)).isOpen_compl
  have h0 : (0 : ℂ) ∈ U := by
    constructor
    · simpa only [mem_setOf_eq, Complex.zero_re, neg_lt_zero] using
        lt_min E₁.exponent_pos E₂.exponent_pos
    · simp
  filter_upwards [hopen.mem_nhds h0] with s hs
  exact constructedZetaContinuation_eq_of_expansion S E₁ E₂ hs.1
    (by simpa only [mem_singleton_iff] using hs.2)

theorem constructedZetaContinuation_deriv_zero_eq_of_expansion
    (S : SpectralControl eigenvalue) (E₁ E₂ : TwoTermExpansion eigenvalue) :
    deriv (constructedZetaContinuation S E₁).zeta 0 =
      deriv (constructedZetaContinuation S E₂).zeta 0 :=
  (constructedZetaContinuation_eventuallyEq_zero_of_expansion S E₁ E₂).deriv_eq

end ArithCoh.Archimedean.HeatZetaBridge
