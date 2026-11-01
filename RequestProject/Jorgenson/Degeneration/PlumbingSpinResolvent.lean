module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinIntegratedNorm
public import RequestProject.Jorgenson.Degeneration.HilbertInverseResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedWeakAdjoint

/-! Actual compact positive resolvent on the SAME original plumbing spin
Hilbert space. The inverse resolvent constructs a genuine densely-defined
self-adjoint unbounded operator. Identification with dbar* dbar is proved in
the domain consumer; the paper factor4 and cylinder comparison are separate. -/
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

def plumbingSpinResolvent :
    PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A →L[ℂ]
      PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A :=
  complexFibreIntegratedWeakResolvent L Q G H

theorem plumbingSpinResolvent_compact :
    IsCompactOperator (plumbingSpinResolvent B τ S P e₁ e₂ he₁ he₂ hcharts A) :=
  complexFibreIntegratedWeakResolvent_isCompactOperator L Q G H

theorem plumbingSpinResolvent_selfAdjoint :
    IsSelfAdjoint (plumbingSpinResolvent B τ S P e₁ e₂ he₁ he₂ hcharts A) :=
  complexFibreIntegratedWeakResolvent_isSelfAdjoint L Q G H

theorem plumbingSpinResolvent_positive :
    (plumbingSpinResolvent B τ S P e₁ e₂ he₁ he₂ hcharts A).IsPositive :=
  complexFibreIntegratedWeakResolvent_isPositive L Q G H

theorem plumbingSpinResolvent_injective :
    Function.Injective (plumbingSpinResolvent B τ S P e₁ e₂ he₁ he₂ hcharts A) :=
  complexFibreIntegratedWeakResolvent_injective L Q G H

theorem plumbingSpinResolvent_contract :
    ‖plumbingSpinResolvent B τ S P e₁ e₂ he₁ he₂ hcharts A‖ ≤ 1 :=
  complexFibreIntegratedWeakResolvent_opNorm_le L Q G H

def plumbingSpinDbarLaplacian :
    PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A →ₗ.[ℂ]
      PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A :=
  HilbertResolvent.laplacian (plumbingSpinResolvent B τ S P e₁ e₂ he₁ he₂ hcharts A)

theorem plumbingSpinDbarLaplacian_selfAdjoint :
    IsSelfAdjoint (plumbingSpinDbarLaplacian B τ S P e₁ e₂ he₁ he₂ hcharts A) :=
  HilbertResolvent.isSelfAdjoint _
    (plumbingSpinResolvent_injective B τ S P e₁ e₂ he₁ he₂ hcharts A)
    (plumbingSpinResolvent_selfAdjoint B τ S P e₁ e₂ he₁ he₂ hcharts A)

theorem plumbingSpinDbarLaplacian_closed :
    (plumbingSpinDbarLaplacian B τ S P e₁ e₂ he₁ he₂ hcharts A).IsClosed :=
  (plumbingSpinDbarLaplacian_selfAdjoint B τ S P e₁ e₂ he₁ he₂ hcharts A).isClosed

theorem plumbingSpinDbarLaplacian_denseDomain :
    Dense ((plumbingSpinDbarLaplacian B τ S P e₁ e₂ he₁ he₂ hcharts A).domain :
      Set (PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A)) :=
  HilbertResolvent.denseDomain _
    (plumbingSpinResolvent_injective B τ S P e₁ e₂ he₁ he₂ hcharts A)
    (plumbingSpinResolvent_selfAdjoint B τ S P e₁ e₂ he₁ he₂ hcharts A)

end ArithCoh.Jorgenson.Degeneration.Plumbing
