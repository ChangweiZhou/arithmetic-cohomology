module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinFormMetric
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinRadialDbarNorm
public import RequestProject.Jorgenson.Degeneration.ConformalAntiholomorphicFormMetric
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinDolbeault

/-! The original spin coefficient Hilbert norm is EXACTLY the integral of
the independently constructed genuine bundle section norm against the SAME
original grafted area. Integrability is proved from actual partition pieces;
it is not inferred from a potentially undefined Bochner integral. -/
@[expose] public noncomputable section
open Set Topology TopologicalSpace MeasureTheory
open scoped ContDiff ENNReal
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface SpinGeometry Conformal Differentials
open ArithCoh.Archimedean.AtlasPort
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
local instance hodgeEnergyMeasurable (B : BaseCharts X) (τ : Parameter) : MeasurableSpace (Fiber B τ) := borel (Fiber B τ)
local instance hodgeEnergyBorel (B : BaseCharts X) (τ : Parameter) : BorelSpace (Fiber B τ) := ⟨rfl⟩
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

/-- Twice the genuine integrated antiholomorphic form energy, matching the
positive Hodge versus Dolbeault quadratic-form convention. Operator identification
with the original paper remains a separate obligation. -/
def plumbingSpinHodgeEnergy : ℝ :=
  2 * ∫ p, plumbingSpinDbarPointFormNormSq B τ S P e₁ e₂ he₁ he₂ hcharts A f p ∂μ

theorem plumbingSpinHodgeEnergy_coefficient :
    plumbingSpinHodgeEnergy B τ S P e₁ e₂ he₁ he₂ hcharts A f =
      4 * ‖plumbingSpinDbar B τ S P e₁ e₂ he₁ he₂ hcharts A
        ⟨complexFibreLineL2Embedding L Q G H f,
          plumbingSpinDbar_smooth_mem_domain B τ S P e₁ e₂ he₁ he₂ hcharts A f⟩‖ ^ 2 := by
  unfold plumbingSpinHodgeEnergy
  rw [plumbingSpinDbarPointFormNormSq_integral]
  ring

end ArithCoh.Jorgenson.Degeneration.Plumbing
