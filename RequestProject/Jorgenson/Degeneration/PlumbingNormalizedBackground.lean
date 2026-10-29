module

public import RequestProject.Jorgenson.Degeneration.PlumbingCuspBackgroundScale
public import RequestProject.Jorgenson.Degeneration.PlumbingGraftedMetric

/-! # One actual globally compatible background metric with cusp bounds on both branches -/

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open scoped ContDiff

namespace ArithCoh.Jorgenson.Degeneration.Conformal

variable {M ι : Type*} [TopologicalSpace M] {c : ι → OpenPartialHomeomorph M ℂ}

/-- A single positive scalar rescales the original global metric in every chart. -/
def scaleAtlasMetric (A : AtlasMetric c) (b : ℝ) (hb : 0 < b) : AtlasMetric c where
  cover := A.cover
  holomorphic := A.holomorphic
  weight i z := b * A.weight i z
  smooth i := contDiffOn_const.mul (A.smooth i)
  positive i z hz := mul_pos hb (A.positive i z hz)
  transform i j z hz := by
    rw [A.transform i j z hz]
    ring

theorem scaleAtlasMetric_weight (A : AtlasMetric c) (b : ℝ) (hb : 0 < b) (i : ι) (z : ℂ) :
    (scaleAtlasMetric A b hb).weight i z = b * A.weight i z := rfl

end ArithCoh.Jorgenson.Degeneration.Conformal

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

open ArithCoh.Jorgenson.Degeneration.Conformal

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X]

variable (B : BaseCharts X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))

/-- Both bounds are obtained from the SAME original global metric and one scale. -/
theorem exists_original_background_scale :
    ∃ b : ℝ, ∃ hb : 0 < b,
      (∀ z ∈ graftTransitionAnnulus,
        (scaleAtlasMetric A b hb).weight ⟨B.first, hfirst⟩ z ≤ cuspDensity z) ∧
      (∀ z ∈ graftTransitionAnnulus,
        (scaleAtlasMetric A b hb).weight ⟨B.second, hsecond⟩ z ≤ cuspDensity z) := by
  have hm (e : BaseMetricIndex X) (hd : Metric.closedBall 0 1 ⊆ e.val.target) :
      ContinuousOn (A.weight e) (Metric.ball 0 1) :=
    (A.smooth e).continuousOn.mono (Metric.ball_subset_closedBall.trans hd)
  have hp (e : BaseMetricIndex X) (hd : Metric.closedBall 0 1 ⊆ e.val.target)
      (z : ℂ) (hz : z ∈ graftTransitionAnnulus) : 0 ≤ A.weight e z := by
    apply (A.positive e z (hd ?_)).le
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [hz.2]
  obtain ⟨b, hb, h₁, h₂⟩ := exists_background_scale_pair
    (A.weight ⟨B.first, hfirst⟩) (A.weight ⟨B.second, hsecond⟩)
    (hm _ B.first_disk) (hm _ B.second_disk)
    (hp _ B.first_disk) (hp _ B.second_disk)
  exact ⟨b, hb, h₁, h₂⟩

/-- The normalized object is an actual globally compatible AtlasMetric, not independent chart weights. -/
def cuspAdaptedBackground : AtlasMetric (baseMetricChart (X := X)) :=
  scaleAtlasMetric A (Classical.choose (exists_original_background_scale B hfirst hsecond A))
    (Classical.choose (Classical.choose_spec (exists_original_background_scale B hfirst hsecond A)))

theorem cuspAdaptedBackground_first_bound (z : ℂ) (hz : z ∈ graftTransitionAnnulus) :
    (cuspAdaptedBackground B hfirst hsecond A).weight ⟨B.first, hfirst⟩ z ≤ cuspDensity z :=
  (Classical.choose_spec (Classical.choose_spec
    (exists_original_background_scale B hfirst hsecond A))).1 z hz

theorem cuspAdaptedBackground_second_bound (z : ℂ) (hz : z ∈ graftTransitionAnnulus) :
    (cuspAdaptedBackground B hfirst hsecond A).weight ⟨B.second, hsecond⟩ z ≤ cuspDensity z :=
  (Classical.choose_spec (Classical.choose_spec
    (exists_original_background_scale B hfirst hsecond A))).2 z hz

end ArithCoh.Jorgenson.Degeneration.Plumbing
