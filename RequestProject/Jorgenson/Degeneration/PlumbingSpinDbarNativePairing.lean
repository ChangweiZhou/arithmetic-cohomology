module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinDbarNativeNorm
public import RequestProject.Jorgenson.Degeneration.SurfaceDbarAreaPairing
public import RequestProject.Jorgenson.Degeneration.IntegralComplexPolarization
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinDolbeault

/-! The original spin coefficient Hilbert norm is EXACTLY the integral of
the independently constructed genuine bundle section norm against the SAME
original grafted area. Integrability is proved from actual partition pieces;
it is not inferred from a potentially undefined Bochner integral. -/
@[expose] public noncomputable section
open Set Topology TopologicalSpace MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface SpinGeometry Conformal Differentials
open ArithCoh.Archimedean.AtlasPort
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
local instance dbarPairingMeasurable (B : BaseCharts X) (τ : Parameter) : MeasurableSpace (Fiber B τ) := borel (Fiber B τ)
local instance dbarPairingBorel (B : BaseCharts X) (τ : Parameter) : BorelSpace (Fiber B τ) := ⟨rfl⟩
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (A : AtlasMetric (baseMetricChart (X := X)))
variable (f : complexFibreOpenSmoothLineZeroSubmodule
  (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤)
local notation "L" => plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts
local notation "Q" => plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts
local notation "G" => plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "H" => plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "E" => surfaceDbarAreaEnergy L G H f
local notation "μ" => graftedArea B τ
  (Eq.mp (congrArg (fun c => c ∈ complexGroupoid.maximalAtlas X) he₁) (hcharts e₁))
  (Eq.mp (congrArg (fun c => c ∈ complexGroupoid.maximalAtlas X) he₂) (hcharts e₂)) A
include A f

variable (g : complexFibreOpenSmoothLineZeroSubmodule
  (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤)

theorem plumbingSpinDbarAreaPairing_integrable : Integrable (surfaceDbarAreaPairing L G H f g) μ :=
  polarizedRealEnergy_integrable μ (fun h => surfaceDbarAreaEnergy L G H h)
    (fun h => plumbingSpinDbarAreaEnergy_integrable B τ S P e₁ e₂ he₁ he₂ hcharts A h) f g

theorem plumbingSpinDbarAreaPairing_integral :
    (∫ p, surfaceDbarAreaPairing L G H f g p ∂μ) =
      ⟪complexFibreLineL2SmoothDbar L Q H G f,complexFibreLineL2SmoothDbar L Q H G g⟫_ℂ := by
  have hn (h : complexFibreOpenSmoothLineZeroSubmodule L ⊤) :
      (∫ p, surfaceDbarAreaEnergy L G H h p ∂μ) = ‖complexFibreLineL2SmoothDbar L Q H G h‖ ^ 2 := by
    have he := plumbingSpinDbar_native_norm_sq B τ S P e₁ e₂ he₁ he₂ hcharts A h
    rw [plumbingSpinDbar_onSmooth] at he
    exact he.symm
  exact polarizedRealEnergy_integral μ (fun h => surfaceDbarAreaEnergy L G H h)
    (fun h => plumbingSpinDbarAreaEnergy_integrable B τ S P e₁ e₂ he₁ he₂ hcharts A h)
    (complexFibreLineL2SmoothDbar L Q H G) hn f g

end ArithCoh.Jorgenson.Degeneration.Plumbing
