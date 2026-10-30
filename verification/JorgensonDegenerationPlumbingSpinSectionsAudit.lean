import RequestProject.Jorgenson.Degeneration.SurfaceSpinDependentSections
import RequestProject.Jorgenson.Degeneration.SurfaceSpinSmoothSections
import RequestProject.Jorgenson.Degeneration.PlumbingSpinBundleSections
import RequestProject.Jorgenson.Degeneration.PlumbingGraftedMetric

#print axioms ArithCoh.Jorgenson.Degeneration.SpinGeometry.spinDependentSection
#print axioms ArithCoh.Jorgenson.Degeneration.SpinGeometry.spinDependentSection_coordinate
#print axioms ArithCoh.Jorgenson.Degeneration.SpinGeometry.spinDependentSection_localTriv
#print axioms ArithCoh.Jorgenson.Degeneration.SpinGeometry.spinDependentSection_continuous
#print axioms ArithCoh.Jorgenson.Degeneration.SpinGeometry.spinSmoothCoefficientExtension
#print axioms ArithCoh.Jorgenson.Degeneration.SpinGeometry.spinSmoothCoefficientExtension_smooth
#print axioms ArithCoh.Jorgenson.Degeneration.SpinGeometry.spinSmoothPointCoefficient
#print axioms ArithCoh.Jorgenson.Degeneration.SpinGeometry.spinSmoothPointCoefficient_continuousOn
#print axioms ArithCoh.Jorgenson.Degeneration.SpinGeometry.spinSmoothPointCoefficient_comp
#print axioms ArithCoh.Jorgenson.Degeneration.SpinGeometry.spinSmoothDependentSection
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinBundleCore_analyticIndex
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinBundleSection
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinBundleSection_continuous
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinBundleSection_localTriv
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinBundleSection_original_coordinate
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinBundlePointNormSq
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinBundlePointNormSq_local
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinBundleSection_original_pointNorm
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.graftedMetric_exterior_weight
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.graftedMetric_neck_weight
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.graftedCoreLength_exact

#check @ArithCoh.Jorgenson.Degeneration.SpinGeometry.spinDependentSection
#check @ArithCoh.Jorgenson.Degeneration.SpinGeometry.spinDependentSection_coordinate
#check @ArithCoh.Jorgenson.Degeneration.SpinGeometry.spinDependentSection_localTriv
#check @ArithCoh.Jorgenson.Degeneration.SpinGeometry.spinDependentSection_continuous
#check @ArithCoh.Jorgenson.Degeneration.SpinGeometry.spinSmoothCoefficientExtension
#check @ArithCoh.Jorgenson.Degeneration.SpinGeometry.spinSmoothCoefficientExtension_smooth
#check @ArithCoh.Jorgenson.Degeneration.SpinGeometry.spinSmoothPointCoefficient
#check @ArithCoh.Jorgenson.Degeneration.SpinGeometry.spinSmoothPointCoefficient_continuousOn
#check @ArithCoh.Jorgenson.Degeneration.SpinGeometry.spinSmoothPointCoefficient_comp
#check @ArithCoh.Jorgenson.Degeneration.SpinGeometry.spinSmoothDependentSection
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinBundleCore_analyticIndex
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinBundleSection
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinBundleSection_continuous
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinBundleSection_localTriv
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinBundleSection_original_coordinate
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinBundlePointNormSq
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinBundlePointNormSq_local
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinBundleSection_original_pointNorm
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.graftedMetric_exterior_weight
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.graftedMetric_neck_weight
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.graftedCoreLength_exact

noncomputable section
open Set Topology TopologicalSpace Bundle
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface SpinGeometry Conformal Differentials
open ArithCoh.Archimedean.AtlasPort
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (f : complexFibreOpenSmoothLineZeroSubmodule
  (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤)
example : ∀ p, (plumbingSpinBundleCore B τ S P e₁ e₂ he₁ he₂).Fiber p :=
  plumbingSpinBundleSection B τ S P e₁ e₂ he₁ he₂ hcharts f
example : Continuous (fun p : Fiber B τ =>
    (⟨p,plumbingSpinBundleSection B τ S P e₁ e₂ he₁ he₂ hcharts f p⟩ :
      (plumbingSpinBundleCore B τ S P e₁ e₂ he₁ he₂).TotalSpace)) :=
  plumbingSpinBundleSection_continuous B τ S P e₁ e₂ he₁ he₂ hcharts f
example (i : S.ι ⊕ Unit) (p : Fiber B τ)
    (hp : p ∈ (differentialChart B τ S i).source) :
    (((plumbingSpinBundleCore B τ S P e₁ e₂ he₁ he₂).localTriv i)
      ⟨p,plumbingSpinBundleSection B τ S P e₁ e₂ he₁ he₂ hcharts f p⟩).2 =
      f.val i ⟨differentialChart B τ S i p,
        ⟨(differentialChart B τ S i).map_source hp,trivial⟩⟩ :=
  plumbingSpinBundleSection_original_coordinate B τ S P e₁ e₂ he₁ he₂ hcharts f i p hp
#print plumbingSpinBundleSection
#print plumbingSpinBundlePointNormSq
end ArithCoh.Jorgenson.Degeneration.Plumbing
