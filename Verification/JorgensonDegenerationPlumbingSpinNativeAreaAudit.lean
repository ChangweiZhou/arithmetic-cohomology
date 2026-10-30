import RequestProject.Jorgenson.Degeneration.ConformalMetricEnlargement
import RequestProject.Jorgenson.Degeneration.ConformalAreaRechart
import RequestProject.Jorgenson.Degeneration.ConformalAreaIntegrals
import RequestProject.Jorgenson.Degeneration.PlumbingSpinNativeArea
import RequestProject.Jorgenson.Degeneration.PlumbingGraftedMetric

#print axioms ArithCoh.Jorgenson.Degeneration.Conformal.enlargement_holomorphic
#print axioms ArithCoh.Jorgenson.Degeneration.Conformal.AtlasMetric.enlarged
#print axioms ArithCoh.Jorgenson.Degeneration.Conformal.AtlasMetric.enlarged_weight_old
#print axioms ArithCoh.Jorgenson.Degeneration.Conformal.AtlasMetric.enlarged_weight_new
#print axioms ArithCoh.Jorgenson.Degeneration.Conformal.AtlasMetric.enlarged_chartArea_old
#print axioms ArithCoh.Jorgenson.Degeneration.Conformal.AtlasMetric.enlarged_chartArea_new
#print axioms ArithCoh.Jorgenson.Degeneration.Conformal.AtlasMetric.enlarged_area
#print axioms ArithCoh.Jorgenson.Degeneration.Conformal.AtlasMetric.rechart_area
#print axioms ArithCoh.Jorgenson.Degeneration.Conformal.AtlasMetric.area_restrict_chart
#print axioms ArithCoh.Jorgenson.Degeneration.Conformal.AtlasMetric.area_lintegral_chart
#print axioms ArithCoh.Jorgenson.Degeneration.Conformal.AtlasMetric.area_integral_chart
#print axioms ArithCoh.Jorgenson.Degeneration.Conformal.AtlasMetric.area_integral_supported
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinNativeArea
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinNativeArea_eq_graftedArea
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.graftedArea_spin_lintegral_chart
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.graftedArea_spin_integral_chart
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.graftedArea_spin_integral_supported
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.graftedMetric_exterior_weight
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.graftedMetric_neck_weight
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.graftedCoreLength_exact

#check @ArithCoh.Jorgenson.Degeneration.Conformal.enlargement_holomorphic
#check @ArithCoh.Jorgenson.Degeneration.Conformal.AtlasMetric.enlarged
#check @ArithCoh.Jorgenson.Degeneration.Conformal.AtlasMetric.enlarged_weight_old
#check @ArithCoh.Jorgenson.Degeneration.Conformal.AtlasMetric.enlarged_weight_new
#check @ArithCoh.Jorgenson.Degeneration.Conformal.AtlasMetric.enlarged_chartArea_old
#check @ArithCoh.Jorgenson.Degeneration.Conformal.AtlasMetric.enlarged_chartArea_new
#check @ArithCoh.Jorgenson.Degeneration.Conformal.AtlasMetric.enlarged_area
#check @ArithCoh.Jorgenson.Degeneration.Conformal.AtlasMetric.rechart_area
#check @ArithCoh.Jorgenson.Degeneration.Conformal.AtlasMetric.area_restrict_chart
#check @ArithCoh.Jorgenson.Degeneration.Conformal.AtlasMetric.area_lintegral_chart
#check @ArithCoh.Jorgenson.Degeneration.Conformal.AtlasMetric.area_integral_chart
#check @ArithCoh.Jorgenson.Degeneration.Conformal.AtlasMetric.area_integral_supported
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinNativeArea
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinNativeArea_eq_graftedArea
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.graftedArea_spin_lintegral_chart
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.graftedArea_spin_integral_chart
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.graftedArea_spin_integral_supported
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.graftedMetric_exterior_weight
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.graftedMetric_neck_weight
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.graftedCoreLength_exact

noncomputable section
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Conformal
open scoped ContDiff
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace ℂ X] [IsManifold complexModel ∞ X]
variable (B : BaseCharts X) (τ : Parameter) (S : ArithCoh.Jorgenson.Surface.FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
example : plumbingSpinNativeArea B τ S hcharts hfirst hsecond A =
    graftedArea B τ hfirst hsecond A :=
  plumbingSpinNativeArea_eq_graftedArea B τ S hcharts hfirst hsecond A
#print plumbingSpinNativeArea
