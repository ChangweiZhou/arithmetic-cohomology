module

public import RequestProject.Archimedean.ChartWeakDpartialCompactHolomorphicMultiplier

/-!
# Compact holomorphic multiplication preserves the actual weak dbar equation

Conjugation turns the accepted complementary weak multiplier theorem into
the forward statement on the same genuine L2 classes and compact carrier.
The existing half-normalized chart derivatives are unchanged.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set Filter
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

theorem chartConj_neg_dbar (t : 𝓓((⊤ : Opens ℂ), ℂ)) :
    chartConj ⊤ (-(chartDbar ⊤ t)) = -(chartDpartial ⊤ (chartConj ⊤ t)) := by
  have hi : chartConj ⊤ (chartConj ⊤ t) = t := by
    apply TestFunction.ext
    intro z
    simp only [chartConj_apply, star_star]
  apply TestFunction.ext
  intro z
  change star (-(chartDbar ⊤ t z)) = -(chartDpartial ⊤ (chartConj ⊤ t) z)
  rw [chartDpartial_eq_conj_dbar_conj, hi, chartConj_apply, star_neg]

theorem ChartHasWeakDbar.conj {u v : ChartL2} (h : ChartHasWeakDbar u v) :
    ChartHasWeakDpartial (chartL2Conj u) (chartL2Conj v) := by
  intro t
  rw [chartL2Conj_inner_test, chartL2Conj_inner_test, chartConj_neg_dbar]
  exact congrArg star (h (chartConj ⊤ t))

/-- Actual compact multiplication commutes with weak dbar when its
coefficient is holomorphic near the original common compact carrier. -/
theorem ChartHasWeakDbar.compact_holomorphic
    {Ω : Opens ℂ} {S : Set ℂ} (hS : IsCompact S) (hsub : S ⊆ Ω)
    {c : ℂ → ℂ} (hc : AnalyticOnNhd ℂ c Ω)
    {u v : ChartL2} (h : ChartHasWeakDbar u v)
    (hu : ∀ᵐ z ∂volume, z ∉ S → u z = 0)
    (hv : ∀ᵐ z ∂volume, z ∉ S → v z = 0) :
    ChartHasWeakDbar
      (chartL2CompactMultiplier S hS c (hc.continuousOn.mono hsub) u)
      (chartL2CompactMultiplier S hS c (hc.continuousOn.mono hsub) v) := by
  have hs (q : ChartL2) (hq : ∀ᵐ z ∂volume, z ∉ S → q z = 0) :
      ∀ᵐ z ∂volume, z ∉ S → chartL2Conj q z = 0 := by
    filter_upwards [coeFn_chartL2Conj q, hq] with z hz hzero hnot
    rw [hz, hzero hnot, star_zero]
  have hm := ChartHasWeakDpartial.compact_conjugate_holomorphic hS hsub hc
    h.conj (hs u hu) (hs v hv)
  have he (q : ChartL2) :
      chartL2Conj (chartL2CompactMultiplier S hS (fun z => star (c z))
        (hc.continuousOn.mono hsub).star (chartL2Conj q)) =
      chartL2CompactMultiplier S hS c (hc.continuousOn.mono hsub) q := by
    apply Lp.ext
    filter_upwards [coeFn_chartL2Conj
        (chartL2CompactMultiplier S hS (fun z => star (c z))
          (hc.continuousOn.mono hsub).star (chartL2Conj q)),
      coeFn_chartL2CompactMultiplier S hS (fun z => star (c z))
        (hc.continuousOn.mono hsub).star (chartL2Conj q),
      coeFn_chartL2Conj q,
      coeFn_chartL2CompactMultiplier S hS c (hc.continuousOn.mono hsub) q]
      with z houter hmul hinner hright
    rw [houter, hmul, hinner, hright]
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz, indicator_of_mem hz, star_mul, star_star, star_star]
      ring
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_mul, star_zero, zero_mul]
  simpa only [he] using hm.conj

end ArithCoh.Archimedean
