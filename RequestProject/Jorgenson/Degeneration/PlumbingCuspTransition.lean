module
public import RequestProject.Jorgenson.Degeneration.ConformalTransitionRefinement
public import RequestProject.Jorgenson.Degeneration.PlumbingCuspMetricWeights

/-! # Actual cusp-atlas transitions equal the original base transitions locally -/
@[expose] public noncomputable section
open Set Topology Filter
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal
variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]

theorem cusp_transition_original_point (B : BaseCharts X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (i j : BaseMetricIndex X ⊕ Bool) {z : ℂ}
    (hz : z ∈ (transition (cuspMetricChart B) i j).source) :
    z ∈ (transition baseMetricChart (cuspOriginalIndex B hfirst hsecond i)
      (cuspOriginalIndex B hfirst hsecond j)).source ∧
    transition (cuspMetricChart B) i j z =
      transition baseMetricChart (cuspOriginalIndex B hfirst hsecond i)
        (cuspOriginalIndex B hfirst hsecond j) z := by
  let I := cuspOriginalIndex B hfirst hsecond i
  let J := cuspOriginalIndex B hfirst hsecond j
  have hp := refined_transition_point _ _ _ _ _ _
    (cuspChartRegion_open B i) (cuspChartRegion_open B j)
    (cuspMetricChart_original B hfirst hsecond i)
    (cuspMetricChart_original B hfirst hsecond j) hz
  have he := I.val.subtypeRestr_symm_trans_subtypeRestr
    (puncturedNormalization_nonempty B) J.val
  have hm := hp.1
  rw [he.1] at hm
  simp only [OpenPartialHomeomorph.restr_source] at hm
  exact ⟨hm.1, hp.2.trans (he.2 hp.1)⟩

theorem cusp_transition_original_deriv (B : BaseCharts X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (i j : BaseMetricIndex X ⊕ Bool) {z : ℂ}
    (hz : z ∈ (transition (cuspMetricChart B) i j).source) :
    deriv (transition (cuspMetricChart B) i j) z =
      deriv (transition baseMetricChart (cuspOriginalIndex B hfirst hsecond i)
        (cuspOriginalIndex B hfirst hsecond j)) z := by
  have hg : (transition (cuspMetricChart B) i j : ℂ → ℂ) =ᶠ[𝓝 z]
      (transition baseMetricChart (cuspOriginalIndex B hfirst hsecond i)
        (cuspOriginalIndex B hfirst hsecond j) : ℂ → ℂ) := by
    filter_upwards [(transition (cuspMetricChart B) i j).open_source.mem_nhds hz] with w hw
    exact (cusp_transition_original_point B hfirst hsecond i j hw).2
  exact hg.deriv_eq

end ArithCoh.Jorgenson.Degeneration.Plumbing
