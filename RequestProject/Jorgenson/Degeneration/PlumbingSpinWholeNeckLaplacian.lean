module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinNeckLaplacian
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinLaplacianSupport
public import RequestProject.Jorgenson.Degeneration.SpinCentralRadialOutputSupport
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinCentralLogOperator
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinNeckModes
public import RequestProject.Jorgenson.Degeneration.SpinCollarRadialCore
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinCentralOperator
public import RequestProject.Jorgenson.Degeneration.SpinLogNeckWeights
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinChartDifferential
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinCentralWeightGerms
public import RequestProject.Jorgenson.Degeneration.PlumbingCentralNeighborhood
public import RequestProject.Jorgenson.Degeneration.SpinSecondOrderLocality
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinChartCutoff
public import RequestProject.Jorgenson.Degeneration.SpinLogWeightedCoefficient
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinChartLaplacian
public import RequestProject.Jorgenson.Degeneration.ChartSecondOrderCutoff
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinFormLaplacian
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinChartAdjointPairing
public import RequestProject.Jorgenson.Degeneration.SurfaceSmoothAdjointDomain
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinChartLinePairing
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinChartDbarPairing
public import RequestProject.Jorgenson.Degeneration.SurfaceSmoothChartCoefficient
public import RequestProject.Jorgenson.Degeneration.ChartCompactSmoothLocalization
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinNativeLinePairing
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinChartNorm
public import RequestProject.Jorgenson.Surface.AtlasPort.GlobalChartTestCoefficients

/-! Genuine compactly supported chart sections on the SAME plumbing spin
bundle, with exact native coordinates and original global dbar domain/action.
This supplies actual supported sections for the collar comparison. -/
@[expose] public noncomputable section
open Set Topology TopologicalSpace MeasureTheory
open scoped ContDiff Distributions InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface SpinGeometry Conformal Differentials
open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)

variable (j : S.ι ⊕ Unit)
variable (u : 𝓓(complexFibreLineFrameTarget
  (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) j,ℂ))
local notation "L" => plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts
local notation "f" => plumbingSpinChartSection B τ S P e₁ e₂ he₁ he₂ hcharts j u
local notation "R" => plumbingSpinAtlas B τ S P e₁ e₂ he₁ he₂ hcharts
include B τ S P e₁ e₂ he₁ he₂ hcharts j u

local instance wholeModeMeasurable : MeasurableSpace (Fiber B τ) := borel (Fiber B τ)
local instance wholeModeBorel : BorelSpace (Fiber B τ) := ⟨rfl⟩
variable (A : AtlasMetric (baseMetricChart (X := X)))
local notation "G" => plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "H" => plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "E" => surfaceDbarAreaEnergy L G H f

variable (g : complexFibreOpenSmoothLineZeroSubmodule
  (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤)
local notation "φ" => differentialChart B τ S
local notation "W" => plumbingSpinAtlasMetric B τ S hcharts (Eq.mp (congrArg (fun c => c ∈ complexGroupoid.maximalAtlas X) he₁) (hcharts e₁)) (Eq.mp (congrArg (fun c => c ∈ complexGroupoid.maximalAtlas X) he₂) (hcharts e₂)) A

omit j u in
theorem plumbingSpinCentralMode_laplacian_all_radial (n : ℤ)
    (v : 𝓓(Spin.centralLogStrip τ,ℂ)) (r θ : ℝ) :
    let w : ℂ := (Spin.orientedCoordinate (Real.pi/τ.logLength) r : ℂ) + (θ : ℂ)*Complex.I
    Spin.logHalfFrame w * complexFibreOriginalLineCoefficient L
      (plumbingSpinChartLaplacianSection B τ S P e₁ e₂ he₁ he₂ hcharts (.inr ())
        (plumbingSpinNeckModeTest B τ S P e₁ e₂ he₁ he₂ hcharts n (Spin.centralProfile τ v)) A)
      (.inr ()) (Complex.exp w) =
      Spin.testAdjoint (2*Real.pi*(Real.pi/τ.logLength)) (Cylinder.frequency n (1/2))
        (Spin.plumbingModeLength_ne_zero τ)
        (Spin.testFactor (2*Real.pi*(Real.pi/τ.logLength)) (Cylinder.frequency n (1/2))
          (Spin.plumbingModeLength_ne_zero τ) (Spin.plumbingRadialTest τ (Spin.centralProfile τ v))) r *
        Cylinder.angularMode n (1/2) (θ/(2*Real.pi)) := by
  dsimp only
  by_cases hs : Spin.orientedCoordinate (Real.pi/τ.logLength) r ∈ Spin.centralLogStrip τ
  · exact plumbingSpinNeckMode_laplacian_radialCore B τ S P e₁ e₂ he₁ he₂ hcharts A n
      (Spin.centralProfile τ v) r θ hs
  · rw [Spin.centralRadialCore_zero τ n v r hs, zero_mul]
    have ho : complexFibreOriginalLineCoefficient L
      (plumbingSpinChartLaplacianSection B τ S P e₁ e₂ he₁ he₂ hcharts (.inr ())
        (plumbingSpinNeckModeTest B τ S P e₁ e₂ he₁ he₂ hcharts n (Spin.centralProfile τ v)) A)
      (.inr ()) (Complex.exp ((Spin.orientedCoordinate (Real.pi/τ.logLength) r : ℂ) + (θ : ℂ)*Complex.I)) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hp
      have ht := plumbingSpinChartLaplacianSection_coefficient_support B τ S P e₁ e₂ he₁ he₂ hcharts
        (.inr ()) (plumbingSpinNeckModeTest B τ S P e₁ e₂ he₁ he₂ hcharts n (Spin.centralProfile τ v)) A hp
      obtain ⟨_,hl⟩ := Spin.regularAnnulusMode_tsupport_log n (Spin.centralProfile τ v)
        (Spin.centralProfile τ v).hasCompactSupport _ ht
      apply hs
      have hc := v.tsupport_subset hl
      simpa [Complex.norm_exp] using hc
    rw [ho,mul_zero]
end ArithCoh.Jorgenson.Degeneration.Plumbing
