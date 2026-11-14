module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinDbarPartitionEnergy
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
local instance dbarNativeMeasurable (B : BaseCharts X) (τ : Parameter) : MeasurableSpace (Fiber B τ) := borel (Fiber B τ)
local instance dbarNativeBorel (B : BaseCharts X) (τ : Parameter) : BorelSpace (Fiber B τ) := ⟨rfl⟩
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

theorem plumbingSpinDbarAreaEnergy_partition (p : Fiber B τ) :
    ∑ i : (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts).frames,
      (Q).weight i p * E p = E p := by
  rw [← Finset.sum_mul,(Q).sum_one p,one_mul]

theorem plumbingSpinDbarAreaEnergy_integrable : Integrable E μ := by
  have hh := integrable_finset_sum Finset.univ (fun i _ =>
    plumbingSpinDbarPartitionEnergy_integrable B τ S P e₁ e₂ he₁ he₂ hcharts A f i)
  exact hh.congr (Filter.Eventually.of_forall fun p =>
    plumbingSpinDbarAreaEnergy_partition B τ S P e₁ e₂ he₁ he₂ hcharts A f p)

theorem plumbingSpinDbarAreaEnergy_integral :
    (∫ p, E p ∂μ) = complexFibreIntegratedDbarEnergy L Q H f := by
  calc
    _ = ∫ p, ∑ i : (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts).frames,
        (Q).weight i p * E p ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun p =>
        (plumbingSpinDbarAreaEnergy_partition B τ S P e₁ e₂ he₁ he₂ hcharts A f p).symm
    _ = ∑ i : (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts).frames,
        ∫ p, (Q).weight i p * E p ∂μ :=
      integral_finset_sum _ (fun i _ =>
        plumbingSpinDbarPartitionEnergy_integrable B τ S P e₁ e₂ he₁ he₂ hcharts A f i)
    _ = complexFibreIntegratedDbarEnergy L Q H f := by
      unfold complexFibreIntegratedDbarEnergy
      apply Finset.sum_congr rfl
      intro i _
      exact plumbingSpinDbarPartitionEnergy_integral B τ S P e₁ e₂ he₁ he₂ hcharts A f i

theorem plumbingSpinDbar_native_norm_sq :
    ‖plumbingSpinDbar B τ S P e₁ e₂ he₁ he₂ hcharts A
      ⟨complexFibreLineL2Embedding L Q G H f,
        plumbingSpinDbar_smooth_mem_domain B τ S P e₁ e₂ he₁ he₂ hcharts A f⟩‖ ^ 2 =
        ∫ p, E p ∂μ := by
  rw [plumbingSpinDbar_onSmooth,complexFibreLineL2SmoothDbar_norm_sq]
  exact (plumbingSpinDbarAreaEnergy_integral B τ S P e₁ e₂ he₁ he₂ hcharts A f).symm

end ArithCoh.Jorgenson.Degeneration.Plumbing
