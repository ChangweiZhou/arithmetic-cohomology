module

public import RequestProject.Archimedean.ChartCauchyRightInverse
public import RequestProject.Archimedean.ChartSmoothCompactLocalization

/-! # Local solvability of the literal scalar Dolbeault equation -/

@[expose] public noncomputable section

open Set Metric
open scoped ContDiff

namespace ArithCoh.Archimedean

/-- Every smooth compactly supported scalar right-hand side has a smooth
solution given by the actual normalized Cauchy transform. -/
theorem exists_contDiff_localDbar_eq_of_hasCompactSupport {f : ℂ → ℂ}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) :
    ∃ u : ℂ → ℂ, ContDiff ℝ ∞ u ∧ localDbar u = f := by
  exact ⟨cauchyTransform f, cauchyTransform_contDiff hc hf,
    localDbar_cauchyTransform hc (hf.of_le (by simp))⟩

/-- The smooth scalar Dolbeault equation is locally solvable at every point
of an arbitrary open chart. The solution is constructed by a genuine compact
cutoff followed by the actual Cauchy transform. -/
theorem exists_contDiff_localDbar_eqOn_ball {U : Set ℂ} (hU : IsOpen U)
    {a : ℂ} (ha : a ∈ U) {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
    ∃ r > 0, ball a r ⊆ U ∧ ∃ u : ℂ → ℂ,
      ContDiff ℝ ∞ u ∧ EqOn (localDbar u) f (ball a r) := by
  obtain ⟨r, hr, hrU, g, hg, hgc, heq⟩ :=
    exists_smoothCompactSupport_eqOn_ball hU ha hf
  obtain ⟨u, hu, hdu⟩ := exists_contDiff_localDbar_eq_of_hasCompactSupport hgc hg
  refine ⟨r, hr, hrU, u, hu, ?_⟩
  simpa only [hdu] using heq

end ArithCoh.Archimedean
