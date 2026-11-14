module
public import RequestProject.Jorgenson.Degeneration.ConformalRestrictedCompatibility

/-! # Actual covering holomorphic atlas of the punctured normalization -/
@[expose] public noncomputable section
open Set Topology TopologicalSpace
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal
variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]

def cuspMetricChart (B : BaseCharts X) : BaseMetricIndex X ⊕ Bool →
    OpenPartialHomeomorph B.puncturedNormalization ℂ
  | .inl i => (i.val.subtypeRestr B.metricExterior_nonempty).lift_openEmbedding
      (cuspExterior_openEmbedding B)
  | .inr false => firstCuspLiftedChart B
  | .inr true => secondCuspLiftedChart B

def cuspOriginalIndex (B : BaseCharts X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) :
    BaseMetricIndex X ⊕ Bool → BaseMetricIndex X
  | .inl i => i
  | .inr false => ⟨B.first,hfirst⟩
  | .inr true => ⟨B.second,hsecond⟩

def cuspChartRegion (B : BaseCharts X) : BaseMetricIndex X ⊕ Bool → Set B.puncturedNormalization
  | .inl _ => range (cuspExteriorInclusion B)
  | .inr false => range (firstCuspInclusion B)
  | .inr true => range (secondCuspInclusion B)

theorem cuspChartRegion_open (B : BaseCharts X) (i : BaseMetricIndex X ⊕ Bool) :
    IsOpen (cuspChartRegion B i) := by
  rcases i with i | b
  · exact (cuspExterior_openEmbedding B).isOpenMap.isOpen_range
  · cases b
    · exact (firstCusp_openEmbedding B).isOpenMap.isOpen_range
    · exact (secondCusp_openEmbedding B).isOpenMap.isOpen_range

theorem cuspMetricChart_original (B : BaseCharts X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) (i : BaseMetricIndex X ⊕ Bool) :
    cuspMetricChart B i ≈
      ((cuspOriginalIndex B hfirst hsecond i).val.subtypeRestr
        (puncturedNormalization_nonempty B)).restr (cuspChartRegion B i) := by
  rcases i with i | b
  · exact cuspExteriorLiftedChart_original B i
  · cases b
    · exact firstCuspLiftedChart_original B
    · exact secondCuspLiftedChart_original B

theorem cuspMetricChart_holomorphic (B : BaseCharts X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) (i j : BaseMetricIndex X ⊕ Bool) :
    transition (cuspMetricChart B) i j ∈ complexGroupoid := by
  apply compatible_lifted_original_charts _ _ _ _ _ _
    (cuspChartRegion_open B i) (cuspChartRegion_open B j)
    (cuspMetricChart_original B hfirst hsecond i)
    (cuspMetricChart_original B hfirst hsecond j)
  exact (A.restrict B.puncturedNormalization (puncturedNormalization_nonempty B)).holomorphic
    (cuspOriginalIndex B hfirst hsecond i) (cuspOriginalIndex B hfirst hsecond j)

end ArithCoh.Jorgenson.Degeneration.Plumbing
