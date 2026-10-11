module

public import RequestProject.Archimedean.HeatConstructedZetaDeterminantScaling

/-! Constructed spectral zeta is determined by the positive heat function,
even when the two spectra have different index types. Equality of the actual
Mellin transforms gives equality near 2; analytic uniqueness then identifies
the continuations and their derivatives at zero. No spectral reindexing or
pointwise eigenvalue relation is assumed. -/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace ArithCoh.Archimedean.HeatZetaBridge

variable {ι κ : Type*} {ev : ι → ℝ} {fv : κ → ℝ}

theorem positiveHeatMellin_eq_of_eqOn
    (hheat : ∀ t : ℝ, 0 < t → positiveHeatFunction ev t = positiveHeatFunction fv t)
    (s : ℂ) :
    mellin (positiveHeatFunction ev) s = mellin (positiveHeatFunction fv) s := by
  unfold mellin
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change (t : ℂ) ^ (s - 1) • positiveHeatFunction ev t =
    (t : ℂ) ^ (s - 1) • positiveHeatFunction fv t
  rw [hheat t ht]

theorem constructedZetaContinuation_poleRemoved_eq_of_positiveHeat
    (S : SpectralControl ev) (T : SpectralControl fv)
    (E : TwoTermExpansion ev) (F : TwoTermExpansion fv)
    (hheat : ∀ t : ℝ, 0 < t → positiveHeatFunction ev t = positiveHeatFunction fv t) :
    EqOn (twoTermMellinZetaPoleRemoved ev E E.time)
      (twoTermMellinZetaPoleRemoved fv F F.time)
      {s : ℂ | -min E.exponent F.exponent < s.re} := by
  have hE : AnalyticOnNhd ℂ (twoTermMellinZetaPoleRemoved ev E E.time)
      {s : ℂ | -min E.exponent F.exponent < s.re} := by
    intro s hs
    change -min E.exponent F.exponent < s.re at hs
    exact S.twoTermMellinZetaPoleRemoved_analyticOnNhd E E.time_pos le_rfl s
      (lt_of_le_of_lt (neg_le_neg (min_le_left E.exponent F.exponent)) hs)
  have hF : AnalyticOnNhd ℂ (twoTermMellinZetaPoleRemoved fv F F.time)
      {s : ℂ | -min E.exponent F.exponent < s.re} := by
    intro s hs
    change -min E.exponent F.exponent < s.re at hs
    exact T.twoTermMellinZetaPoleRemoved_analyticOnNhd F F.time_pos le_rfl s
      (lt_of_le_of_lt (neg_le_neg (min_le_right E.exponent F.exponent)) hs)
  have hmin : 0 < min E.exponent F.exponent := lt_min E.exponent_pos F.exponent_pos
  have hbase : (2 : ℂ) ∈ {s : ℂ | -min E.exponent F.exponent < s.re} := by
    change -min E.exponent F.exponent < (2 : ℂ).re
    norm_num
    linarith
  have hevent : twoTermMellinZetaPoleRemoved ev E E.time =ᶠ[𝓝 (2 : ℂ)]
      twoTermMellinZetaPoleRemoved fv F F.time := by
    have hopen : IsOpen {s : ℂ | 1 < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (2 : ℂ) ∈ {s : ℂ | 1 < s.re} by norm_num)] with s hs
    have hs1 : s ≠ 1 := by
      intro h
      simpa only [h, Complex.one_re, lt_self_iff_false] using hs
    rw [twoTermMellinZetaPoleRemoved_eq E E.time hs1,
      twoTermMellinZetaPoleRemoved_eq F F.time hs1,
      S.twoTermMellinZeta_eq_positiveHeatMellin E E.time_pos le_rfl hs,
      T.twoTermMellinZeta_eq_positiveHeatMellin F F.time_pos le_rfl hs,
      positiveHeatMellin_eq_of_eqOn hheat s]
  exact hE.eqOn_of_preconnected_of_eventuallyEq hF
    (convex_halfSpace_re_gt (-min E.exponent F.exponent)).isPreconnected hbase hevent

theorem constructedZetaContinuation_eq_of_positiveHeat
    (S : SpectralControl ev) (T : SpectralControl fv)
    (E : TwoTermExpansion ev) (F : TwoTermExpansion fv)
    (hheat : ∀ t : ℝ, 0 < t → positiveHeatFunction ev t = positiveHeatFunction fv t)
    {s : ℂ} (hs : -min E.exponent F.exponent < s.re) (hs1 : s ≠ 1) :
    (constructedZetaContinuation S E).zeta s =
      (constructedZetaContinuation T F).zeta s := by
  have h := constructedZetaContinuation_poleRemoved_eq_of_positiveHeat S T E F hheat hs
  rw [twoTermMellinZetaPoleRemoved_eq E E.time hs1,
    twoTermMellinZetaPoleRemoved_eq F F.time hs1] at h
  exact mul_left_cancel₀ (sub_ne_zero.mpr hs1) h

theorem constructedZetaContinuation_eventuallyEq_zero_of_positiveHeat
    (S : SpectralControl ev) (T : SpectralControl fv)
    (E : TwoTermExpansion ev) (F : TwoTermExpansion fv)
    (hheat : ∀ t : ℝ, 0 < t → positiveHeatFunction ev t = positiveHeatFunction fv t) :
    (constructedZetaContinuation S E).zeta =ᶠ[𝓝 (0 : ℂ)]
      (constructedZetaContinuation T F).zeta := by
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
  exact constructedZetaContinuation_eq_of_positiveHeat S T E F hheat hs.1
    (by simpa only [mem_singleton_iff] using hs.2)

theorem constructedZetaContinuation_deriv_zero_eq_of_positiveHeat
    (S : SpectralControl ev) (T : SpectralControl fv)
    (E : TwoTermExpansion ev) (F : TwoTermExpansion fv)
    (hheat : ∀ t : ℝ, 0 < t → positiveHeatFunction ev t = positiveHeatFunction fv t) :
    deriv (constructedZetaContinuation S E).zeta 0 =
      deriv (constructedZetaContinuation T F).zeta 0 :=
  (constructedZetaContinuation_eventuallyEq_zero_of_positiveHeat S T E F hheat).deriv_eq

theorem constructedZetaDeterminant_eq_of_positiveHeat
    (S : SpectralControl ev) (T : SpectralControl fv)
    (E : TwoTermExpansion ev) (F : TwoTermExpansion fv)
    (hheat : ∀ t : ℝ, 0 < t → positiveHeatFunction ev t = positiveHeatFunction fv t) :
    constructedZetaDeterminant S E = constructedZetaDeterminant T F := by
  unfold constructedZetaDeterminant
  rw [constructedZetaContinuation_deriv_zero_eq_of_positiveHeat S T E F hheat]

end ArithCoh.Archimedean.HeatZetaBridge
