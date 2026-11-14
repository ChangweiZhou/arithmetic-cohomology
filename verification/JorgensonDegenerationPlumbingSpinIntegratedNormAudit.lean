import RequestProject.Jorgenson.Degeneration.PlumbingSpinSectionEnergy
import RequestProject.Jorgenson.Degeneration.ConformalAreaSupportedEnergy
import RequestProject.Jorgenson.Degeneration.PlumbingSpinPartitionEnergy
import RequestProject.Jorgenson.Degeneration.PlumbingSpinIntegratedNorm
import RequestProject.Jorgenson.Degeneration.PlumbingGraftedMetric

#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinSectionEnergy
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinSectionEnergy_chart
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinSectionEnergy_nonneg
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinSectionEnergy_continuous
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinSectionEnergy_original_chart
#print axioms ArithCoh.Jorgenson.Degeneration.Conformal.AtlasMetric.area_lintegral_supported
#print axioms ArithCoh.Jorgenson.Degeneration.Conformal.AtlasMetric.area_integrable_supported_of_coordinate
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinPartitionEnergy_continuous
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinPartitionEnergy_support
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinPartitionEnergy_coordinate
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinPartitionEnergy_integrable
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinPartitionEnergy_integral
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinSectionEnergy_partition
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinSectionEnergy_integrable
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinSectionEnergy_integral
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinL2Embedding_native_norm_sq
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.graftedMetric_exterior_weight
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.graftedMetric_neck_weight
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.graftedCoreLength_exact

#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinSectionEnergy
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinSectionEnergy_chart
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinSectionEnergy_nonneg
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinSectionEnergy_continuous
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinSectionEnergy_original_chart
#check @ArithCoh.Jorgenson.Degeneration.Conformal.AtlasMetric.area_lintegral_supported
#check @ArithCoh.Jorgenson.Degeneration.Conformal.AtlasMetric.area_integrable_supported_of_coordinate
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinPartitionEnergy_continuous
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinPartitionEnergy_support
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinPartitionEnergy_coordinate
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinPartitionEnergy_integrable
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinPartitionEnergy_integral
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinSectionEnergy_partition
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinSectionEnergy_integrable
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinSectionEnergy_integral
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinL2Embedding_native_norm_sq
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.graftedMetric_exterior_weight
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.graftedMetric_neck_weight
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.graftedCoreLength_exact

noncomputable section
open Set Topology TopologicalSpace MeasureTheory
open scoped ContDiff
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Surface
open ArithCoh.Archimedean.AtlasPort
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace ℂ X] [IsManifold complexModel ∞ X]
local instance (B : BaseCharts X) (τ : Parameter) : MeasurableSpace (Fiber B τ) := borel (Fiber B τ)
local instance (B : BaseCharts X) (τ : Parameter) : BorelSpace (Fiber B τ) := ⟨rfl⟩
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (f : complexFibreOpenSmoothLineZeroSubmodule
    (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤)
example :
    ‖complexFibreLineL2Embedding (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
      (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts)
      (plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f‖ ^ 2 =
    ∫ p, plumbingSpinBundlePointNormSq B τ S P e₁ e₂ he₁ he₂ hcharts A p
      (plumbingSpinBundleSection B τ S P e₁ e₂ he₁ he₂ hcharts f p)
      ∂graftedArea B τ (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A :=
  plumbingSpinL2Embedding_native_norm_sq B τ S P e₁ e₂ he₁ he₂ hcharts A f
#print plumbingSpinSectionEnergy
