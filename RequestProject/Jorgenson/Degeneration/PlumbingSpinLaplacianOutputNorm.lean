module
public import RequestProject.Jorgenson.Degeneration.SpinSeparatedAnnulusMass
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinWholeNeckLaplacian
public import RequestProject.Jorgenson.Degeneration.SpinNeckMetric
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

local instance outputNormMeasurable : MeasurableSpace (Fiber B τ) := borel (Fiber B τ)
local instance outputNormBorel : BorelSpace (Fiber B τ) := ⟨rfl⟩
variable (A : AtlasMetric (baseMetricChart (X := X)))
local notation "G" => plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "H" => plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "E" => surfaceDbarAreaEnergy L G H f

variable (g : complexFibreOpenSmoothLineZeroSubmodule
  (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤)
local notation "φ" => differentialChart B τ S
local notation "W" => plumbingSpinAtlasMetric B τ S hcharts (Eq.mp (congrArg (fun c => c ∈ complexGroupoid.maximalAtlas X) he₁) (hcharts e₁)) (Eq.mp (congrArg (fun c => c ∈ complexGroupoid.maximalAtlas X) he₂) (hcharts e₂)) A

omit j u in
theorem plumbingSpinCentralMode_output_norm (n : ℤ)
    (v : 𝓓(Spin.centralLogStrip τ,ℂ)) {z : ℂ} (hz : z ∈ τ.neck) :
    ‖complexFibreOriginalLineCoefficient L
      (plumbingSpinChartLaplacianSection B τ S P e₁ e₂ he₁ he₂ hcharts (.inr ())
        (plumbingSpinNeckModeTest B τ S P e₁ e₂ he₁ he₂ hcharts n (Spin.centralProfile τ v)) A)
      (.inr ()) z‖^2 * ‖z‖ =
    ‖Spin.testAdjoint (2*Real.pi*(Real.pi/τ.logLength)) (Cylinder.frequency n (1/2))
        (Spin.plumbingModeLength_ne_zero τ)
        (Spin.testFactor (2*Real.pi*(Real.pi/τ.logLength)) (Cylinder.frequency n (1/2))
          (Spin.plumbingModeLength_ne_zero τ) (Spin.plumbingRadialTest τ (Spin.centralProfile τ v)))
        (Spin.inverseOrientedCoordinate (Real.pi/τ.logLength) (Real.log ‖z‖))‖^2 := by
  have h0 : z ≠ 0 := norm_pos_iff.mp ((norm_nonneg τ.value).trans_lt hz.1)
  have ha : 0 < Real.pi/τ.logLength := div_pos Real.pi_pos τ.logLength_pos
  have hs : Real.log ‖z‖ ∈ Ioo (-Real.pi/(Real.pi/τ.logLength)) 0 := by
    have hl : -Real.pi/(Real.pi/τ.logLength) = -τ.logLength := by field_simp
    rw [hl]
    exact neck_log_mem τ hz
  have hw : ((Spin.orientedCoordinate (Real.pi/τ.logLength)
      (Spin.inverseOrientedCoordinate (Real.pi/τ.logLength) (Real.log ‖z‖)) : ℂ) +
      ((Complex.log z).im : ℂ)*Complex.I) = Complex.log z := by
    rw [Spin.orientedCoordinate_inverse ha hs]
    simpa only [Complex.log_re] using Complex.re_add_im (Complex.log z)
  have he := plumbingSpinCentralMode_laplacian_all_radial B τ S P e₁ e₂ he₁ he₂ hcharts A n v
    (Spin.inverseOrientedCoordinate (Real.pi/τ.logLength) (Real.log ‖z‖)) (Complex.log z).im
  dsimp only at he
  rw [hw, Complex.exp_log h0] at he
  have hn := congrArg (fun x : ℂ => ‖x‖^2) he
  dsimp only at hn
  rw [norm_mul,mul_pow,norm_mul,mul_pow,Cylinder.angularMode_norm,one_pow,mul_one,
    Spin.logHalfFrame_norm_square,Complex.exp_log h0] at hn
  exact (mul_comm _ _).trans hn
local instance outputNormDecidable (p : Prop) : Decidable p := Classical.propDecidable p
omit j u in
theorem plumbingSpinCentralMode_output_norm_all (n : ℤ)
    (v : 𝓓(Spin.centralLogStrip τ,ℂ)) {z : ℂ} (h0 : z ≠ 0) :
    ‖complexFibreOriginalLineCoefficient L
      (plumbingSpinChartLaplacianSection B τ S P e₁ e₂ he₁ he₂ hcharts (.inr ())
        (plumbingSpinNeckModeTest B τ S P e₁ e₂ he₁ he₂ hcharts n (Spin.centralProfile τ v)) A)
      (.inr ()) z‖^2 * ‖z‖ =
    ‖(if Real.log ‖z‖ ∈ Spin.annulusLogStrip τ then
      Spin.testAdjoint (2*Real.pi*(Real.pi/τ.logLength)) (Cylinder.frequency n (1/2))
        (Spin.plumbingModeLength_ne_zero τ)
        (Spin.testFactor (2*Real.pi*(Real.pi/τ.logLength)) (Cylinder.frequency n (1/2))
          (Spin.plumbingModeLength_ne_zero τ) (Spin.plumbingRadialTest τ (Spin.centralProfile τ v)))
        (Spin.inverseOrientedCoordinate (Real.pi/τ.logLength) (Real.log ‖z‖)) else 0)‖^2 := by
  classical
  by_cases hz : z ∈ τ.neck
  · have hs : Real.log ‖z‖ ∈ Spin.annulusLogStrip τ := neck_log_mem τ hz
    rw [if_pos hs]
    exact plumbingSpinCentralMode_output_norm B τ S P e₁ e₂ he₁ he₂ hcharts A n v hz
  · have hs : Real.log ‖z‖ ∉ Spin.annulusLogStrip τ :=
      fun h => hz (Spin.neck_mem_of_log_mem τ h0 h)
    rw [if_neg hs]
    have ho : complexFibreOriginalLineCoefficient L
      (plumbingSpinChartLaplacianSection B τ S P e₁ e₂ he₁ he₂ hcharts (.inr ())
        (plumbingSpinNeckModeTest B τ S P e₁ e₂ he₁ he₂ hcharts n (Spin.centralProfile τ v)) A)
      (.inr ()) z = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hp
      have ht := plumbingSpinChartLaplacianSection_coefficient_support B τ S P e₁ e₂ he₁ he₂ hcharts
        (.inr ()) (plumbingSpinNeckModeTest B τ S P e₁ e₂ he₁ he₂ hcharts n (Spin.centralProfile τ v)) A hp
      have hm := (plumbingSpinNeckModeTest B τ S P e₁ e₂ he₁ he₂ hcharts n
        (Spin.centralProfile τ v)).tsupport_subset ht
      exact hz (by simpa only [plumbingSpinNeckTarget] using hm)
    simp [ho]
open MeasureTheory
omit j u in
theorem plumbingSpinCentralMode_output_model_integral (n : ℤ)
    (v : 𝓓(Spin.centralLogStrip τ,ℂ)) :
    (∫ z : ℂ, neckModelDensity τ z * (Spin.neckFrameMetric τ z * Complex.normSq
      (complexFibreOriginalLineCoefficient L
        (plumbingSpinChartLaplacianSection B τ S P e₁ e₂ he₁ he₂ hcharts (.inr ())
          (plumbingSpinNeckModeTest B τ S P e₁ e₂ he₁ he₂ hcharts n (Spin.centralProfile τ v)) A)
        (.inr ()) z))) =
      2*Real.pi * ∫ r, ‖Spin.testAdjoint (2*Real.pi*(Real.pi/τ.logLength)) (Cylinder.frequency n (1/2))
        (Spin.plumbingModeLength_ne_zero τ)
        (Spin.testFactor (2*Real.pi*(Real.pi/τ.logLength)) (Cylinder.frequency n (1/2))
          (Spin.plumbingModeLength_ne_zero τ) (Spin.plumbingRadialTest τ (Spin.centralProfile τ v))) r‖^2 := by
  apply Spin.separatedAnnulus_radial_integral
  intro z hz
  exact plumbingSpinCentralMode_output_norm_all B τ S P e₁ e₂ he₁ he₂ hcharts A n v hz
end ArithCoh.Jorgenson.Degeneration.Plumbing

