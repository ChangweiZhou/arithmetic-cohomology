module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenVolterraRemainder
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenCountedSquareIntegrability
public import RequestProject.Archimedean.HeatKernelCorrectedSchurSquare
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent

/-! The actual corrected counted kernel has finite target support, a
genuine L2 Schur action, and an exact basis-square sum on counted-plane L2.
No identification with the original global heat family is assumed. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort.UHG
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (ED : FrozenEnvelopeData 𝔛 P A H)

local instance correctedCountedSquareIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "Q" => complexFibreFrozenCountedChartKernel 𝔛 P A
local notation "E" => complexFibreFrozenResidualCountedChartKernel 𝔛 P A H
local notation "B" => ED.B
local notation "b" => ED.b
local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H ED
local notation "D" => complexFibreFrozenCountedTargetSupport 𝔛 P
local notation "Hcorr" => complexFibreFrozenCorrectedCountedKernel 𝔛 P A H

def complexFibreFrozenCorrectedCountedSchur (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    L2SchurKernel μ μ :=
  measureHeatCorrectedSchurKernel μ
    (ED.B_pos).le
    (ED.b_pos).le
    (ED.envQ)
    (ED.envE)
    ht (htτ.trans (complexFibreFrozenResidualResolventTime_le_one 𝔛 P A H ED))
    (lt_of_le_of_lt (complexFibreFrozenResidualResolventTime_small 𝔛 P A H ED t htτ)
      (by norm_num))

theorem complexFibreFrozenCorrectedCountedSchur_kernel
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    (complexFibreFrozenCorrectedCountedSchur 𝔛 P A H ED t ht htτ).kernel = Hcorr t :=
  measureHeatCorrectedSchurKernel_kernel μ _ _ _ _ _ _ _

def complexFibreFrozenCorrectedCountedSquareBound (t : ℝ) : ℝ :=
  ((B/t + (4*B*b / Real.sqrt t) * (1 - 2*Real.pi*b*Real.sqrt t)⁻¹) *
    (B + (2*B*b*Real.sqrt t) * (1 - 2*Real.pi*b*Real.sqrt t)⁻¹)) * (μ).real D

theorem complexFibreFrozenCorrectedCountedKernel_memLp_two_and_square_bound
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    MemLp (Function.uncurry (Hcorr t)) 2 ((μ).prod μ) ∧
      (∫ z : (P.frames × ℂ) × (P.frames × ℂ), ‖Hcorr t z.1 z.2‖^2 ∂(μ).prod μ) ≤
        complexFibreFrozenCorrectedCountedSquareBound 𝔛 P A H ED t :=
  measureHeatCorrectedKernel_memLp_two_of_finite_target_support μ
    (ED.B_pos).le
    (ED.b_pos).le
    (ED.envQ)
    (ED.envE)
    ht (htτ.trans (complexFibreFrozenResidualResolventTime_le_one 𝔛 P A H ED))
    (lt_of_le_of_lt (complexFibreFrozenResidualResolventTime_small 𝔛 P A H ED t htτ)
      (by norm_num))
    (complexFibreFrozenCountedTargetSupport_measurable 𝔛 P)
    (complexFibreFrozenCountedTargetSupport_measure_ne_top 𝔛 P)
    (fun x hx s z => complexFibreFrozenCountedChartKernel_target_zero 𝔛 P A s hx z)

end ArithCoh.Archimedean.AtlasPort.UHG