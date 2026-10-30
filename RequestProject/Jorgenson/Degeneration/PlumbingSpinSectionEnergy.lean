module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinBundleSections
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinNativeArea
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedLineEnergy

/-! Actual intrinsic squared norm of a genuine plumbing bundle section.
Its local expression and global continuity follow from the original native
bundle comparison, not an assumed section or metric identification. -/
@[expose] public noncomputable section
open Set Topology TopologicalSpace MeasureTheory
open scoped ContDiff ENNReal
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface SpinGeometry Conformal Differentials
open ArithCoh.Archimedean.AtlasPort
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (A : AtlasMetric (baseMetricChart (X := X)))
variable (f : complexFibreOpenSmoothLineZeroSubmodule
  (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤)
local notation "R" => plumbingSpinAtlas B τ S P e₁ e₂ he₁ he₂ hcharts

def plumbingSpinSectionEnergy (p : Fiber B τ) : ℝ :=
  plumbingSpinBundlePointNormSq B τ S P e₁ e₂ he₁ he₂ hcharts A p
    (plumbingSpinBundleSection B τ S P e₁ e₂ he₁ he₂ hcharts f p)

theorem plumbingSpinSectionEnergy_chart (i : S.ι ⊕ Unit) (p : Fiber B τ)
    (hp : p ∈ (differentialChart B τ S i).source) :
    plumbingSpinSectionEnergy B τ S P e₁ e₂ he₁ he₂ hcharts A f p =
      plumbingSpinFrameMetric B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A i
        (differentialChart B τ S i p) * ‖spinSmoothPointCoefficient R f i p‖ ^ 2 := by
  rw [plumbingSpinSectionEnergy,
    plumbingSpinBundlePointNormSq_local B τ S P e₁ e₂ he₁ he₂ hcharts A i p hp,
    plumbingSpinBundleSection_localTriv B τ S P e₁ e₂ he₁ he₂ hcharts f i p hp]

theorem plumbingSpinSectionEnergy_nonneg (p : Fiber B τ) :
    0 ≤ plumbingSpinSectionEnergy B τ S P e₁ e₂ he₁ he₂ hcharts A f p := by
  obtain ⟨i,hi⟩ := (plumbingDifferentialAtlas B τ S hcharts
    (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂)).cover p
  rw [plumbingSpinSectionEnergy_chart B τ S P e₁ e₂ he₁ he₂ hcharts A f i p hi]
  exact mul_nonneg (plumbingSpinFrameMetric_positive B τ S hcharts
    (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A i ((differentialChart B τ S i).map_source hi)).le
    (sq_nonneg _)

theorem plumbingSpinSectionEnergy_continuous :
    Continuous (plumbingSpinSectionEnergy B τ S P e₁ e₂ he₁ he₂ hcharts A f) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨i,hi⟩ := (plumbingDifferentialAtlas B τ S hcharts
    (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂)).cover p
  have hw : ContinuousOn (fun q =>
      plumbingSpinFrameMetric B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A i
        (differentialChart B τ S i q)) (differentialChart B τ S i).source :=
    (plumbingSpinFrameMetric_smooth B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A i).continuousOn.comp
      (differentialChart B τ S i).continuousOn (fun q hq => (differentialChart B τ S i).map_source hq)
  have hc := (spinSmoothPointCoefficient_continuousOn R f i).norm.pow 2
  have hh := (hw.mul hc).continuousAt ((differentialChart B τ S i).open_source.mem_nhds hi)
  apply hh.congr_of_eventuallyEq
  filter_upwards [(differentialChart B τ S i).open_source.mem_nhds hi] with q hq
  exact plumbingSpinSectionEnergy_chart B τ S P e₁ e₂ he₁ he₂ hcharts A f i q hq

theorem plumbingSpinSectionEnergy_original_chart (i : S.ι ⊕ Unit) (z : ℂ)
    (hz : z ∈ (differentialChart B τ S i).target) :
    plumbingSpinSectionEnergy B τ S P e₁ e₂ he₁ he₂ hcharts A f
      ((differentialChart B τ S i).symm z) =
      plumbingSpinFrameMetric B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A i z *
        Complex.normSq (complexFibreOriginalLineCoefficient
          (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) f i z) := by
  rw [plumbingSpinSectionEnergy_chart B τ S P e₁ e₂ he₁ he₂ hcharts A f i _
    ((differentialChart B τ S i).map_target hz)]
  change plumbingSpinFrameMetric B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A i
      ((differentialChart B τ S i) ((differentialChart B τ S i).symm z)) *
      ‖spinSmoothCoefficientExtension R f i
        ((differentialChart B τ S i) ((differentialChart B τ S i).symm z))‖ ^ 2 = _
  rw [(differentialChart B τ S i).right_inv hz]
  have hh := (f.property.1 i).choose_spec.2
    ⟨z,⟨hz,trivial⟩⟩
  change spinSmoothCoefficientExtension R f i z = _ at hh
  have hc : complexFibreOriginalLineCoefficient
      (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) f i z =
      f.val i ⟨z,⟨hz,trivial⟩⟩ := dif_pos hz
  rw [hh,hc,Complex.normSq_eq_norm_sq]

end ArithCoh.Jorgenson.Degeneration.Plumbing
