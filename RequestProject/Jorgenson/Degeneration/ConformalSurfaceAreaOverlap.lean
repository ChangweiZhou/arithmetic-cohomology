module

public import RequestProject.Jorgenson.Degeneration.ConformalAreaChartMeasure

/-! # Agreement of actual local surface measures on atlas overlaps -/

@[expose] public noncomputable section
open Set Topology MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Conformal
variable {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {c : ι → OpenPartialHomeomorph M ℂ}

/-- The coordinate region of an actual surface subset in an original chart. -/
def chartRegion (i : ι) (s : Set M) : Set ℂ := (c i).target ∩ (c i).symm ⁻¹' s

theorem chartRegion_measurable (i : ι) (s : Set M) (hs : MeasurableSet s) :
    MeasurableSet (chartRegion (c := c) i s) := by
  have hm : Measurable (fun z : (c i).target => (c i).symm z) :=
    (continuousOn_iff_continuous_restrict.mp (c i).symm.continuousOn).measurable
  have hi := (MeasurableEmbedding.subtype_coe (c i).open_target.measurableSet).measurableSet_image.mpr
    (hm hs)
  convert hi using 1
  ext z
  simp [chartRegion, and_comm]

theorem AtlasMetric.chartArea_region (A : AtlasMetric c) (i : ι)
    (s : Set M) (hs : MeasurableSet s) :
    A.chartArea i s = A.coordinateArea i (chartRegion (c := c) i s) := by
  rw [A.chartArea_apply i s hs]
  unfold chartRegion
  rw [inter_comm, measure_inter_conull (A.coordinateArea_target_compl i)]

omit [MeasurableSpace M] [BorelSpace M] in
/-- The original chart transition maps the actual first region onto the actual second one. -/
theorem transition_image_chartRegion (i j : ι) (s : Set M)
    (hsub : s ⊆ (c i).source ∩ (c j).source) :
    (transition c i j) '' chartRegion (c := c) i s = chartRegion (c := c) j s := by
  ext w
  constructor
  · rintro ⟨z, ⟨hzt, hzs⟩, rfl⟩
    have hj := (hsub hzs).2
    refine ⟨(c j).map_source hj, ?_⟩
    change (c j).symm ((c j) ((c i).symm z)) ∈ s
    rwa [(c j).left_inv hj]
  · rintro ⟨hwt, hws⟩
    have hi := (hsub hws).1
    refine ⟨(c i) ((c j).symm w), ⟨(c i).map_source hi, ?_⟩, ?_⟩
    · change (c i).symm ((c i) ((c j).symm w)) ∈ s
      rwa [(c i).left_inv hi]
    · change (c j) ((c i).symm ((c i) ((c j).symm w))) = w
      rw [(c i).left_inv hi, (c j).right_inv hwt]

/-- Actual pushed-forward local surface measures agree on every measurable overlap subset. -/
theorem AtlasMetric.chartArea_overlap (A : AtlasMetric c) (i j : ι)
    (s : Set M) (hs : MeasurableSet s) (hsub : s ⊆ (c i).source ∩ (c j).source) :
    A.chartArea i s = A.chartArea j s := by
  rw [A.chartArea_region i s hs, A.chartArea_region j s hs]
  rw [← transition_image_chartRegion i j s hsub]
  symm
  apply A.coordinateArea_overlap i j _ (chartRegion_measurable i s hs)
  intro z hz
  exact ⟨hz.1, (hsub hz.2).2⟩

end ArithCoh.Jorgenson.Degeneration.Conformal
