module
public import RequestProject.Jorgenson.Degeneration.ConformalGlobalArea

/-! # Global native area of actual coordinate neighborhoods -/
@[expose] public noncomputable section
open Set Topology MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Conformal
variable {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [Nonempty M] {c : ι → OpenPartialHomeomorph M ℂ}

theorem AtlasMetric.area_chart_image (A : AtlasMetric c) (i : ι)
    (s : Set ℂ) (hs : IsOpen s) (hsub : s ⊆ (c i).target) :
    A.area ((c i).symm '' s) = ∫⁻ z in s, ENNReal.ofReal (A.weight i z) := by
  have he : (c i).target ∩ s = s := inter_eq_right.mpr hsub
  have ho : IsOpen ((c i).symm '' s) := by
    simpa only [OpenPartialHomeomorph.symm_source, he] using
      (c i).symm.isOpen_image_source_inter hs
  have hp : (c i).symm '' s ⊆ (c i).source := by
    rintro _ ⟨z, hz, rfl⟩
    exact (c i).map_target (hsub hz)
  have hr : chartRegion (c := c) i ((c i).symm '' s) = s := by
    ext z
    constructor
    · rintro ⟨hz, w, hw, heq⟩
      have hwz := (c i).symm.injOn (hsub hw) hz heq
      rwa [hwz] at hw
    · intro hz
      exact ⟨hsub hz, z, hz, rfl⟩
  rw [A.area_apply i _ ho.measurableSet hp, A.chartArea_region i _ ho.measurableSet,
    A.coordinateArea_apply i _ (chartRegion_measurable i _ ho.measurableSet)
      (fun z hz => hz.1), hr]

end ArithCoh.Jorgenson.Degeneration.Conformal
