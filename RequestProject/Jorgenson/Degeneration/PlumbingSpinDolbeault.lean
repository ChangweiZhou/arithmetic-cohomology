module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinAnalyticData
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedDbarOperator

/-! The actual densely-defined closed global Dolbeault operator on the
constructed compact plumbing spin line, with the original grafted area and
intrinsic square-root metric. It is the closed graph of the original smooth
coefficient differential. Paper-scaled Laplacian and cylinder-domain attachment
are subsequent obligations; no such comparison is assumed here. -/
@[expose] public noncomputable section
open Set Topology TopologicalSpace
open scoped ContDiff InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface SpinGeometry Conformal Differentials
open ArithCoh.Archimedean.AtlasPort
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (A : AtlasMetric (baseMetricChart (X := X)))

local notation "L" => plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts
local notation "Q" => plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts
local notation "G" => plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "H" => plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A

abbrev PlumbingSpinL2 := ComplexFibreLineL2 L Q G H
abbrev PlumbingSpinFormL2 := ComplexFibreFormL2 L Q H

def plumbingSpinDbar : PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A →ₗ.[ℂ]
    PlumbingSpinFormL2 B τ S P e₁ e₂ he₁ he₂ hcharts A :=
  complexFibreIntegratedDbarOperator L Q G H

theorem plumbingSpinDbar_isClosed :
    (plumbingSpinDbar B τ S P e₁ e₂ he₁ he₂ hcharts A).IsClosed :=
  complexFibreIntegratedDbarOperator_isClosed L Q G H

theorem plumbingSpinDbar_denseDomain :
    Dense ((plumbingSpinDbar B τ S P e₁ e₂ he₁ he₂ hcharts A).domain :
      Set (PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A)) :=
  complexFibreIntegratedDbarOperator_denseDomain L Q G H

theorem plumbingSpinDbar_smooth_mem_domain (f : ComplexFibreLineEnergySection L Q G H) :
    complexFibreLineL2Embedding L Q G H f ∈
      (plumbingSpinDbar B τ S P e₁ e₂ he₁ he₂ hcharts A).domain :=
  complexFibreLineL2Embedding_mem_dbarDomain L Q G H f

theorem plumbingSpinDbar_onSmooth (f : ComplexFibreLineEnergySection L Q G H) :
    plumbingSpinDbar B τ S P e₁ e₂ he₁ he₂ hcharts A
      ⟨complexFibreLineL2Embedding L Q G H f,
        plumbingSpinDbar_smooth_mem_domain B τ S P e₁ e₂ he₁ he₂ hcharts A f⟩ =
      complexFibreLineL2SmoothDbar L Q H G f :=
  complexFibreIntegratedDbarOperator_onSmooth L Q G H f

end ArithCoh.Jorgenson.Degeneration.Plumbing
