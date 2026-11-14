module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenVolterraRemainder
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenCountedSquareIntegrability
public import RequestProject.Archimedean.HeatKernelCorrectedSchurSquare
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreFrozenResidualResolvent

/-! The actual corrected counted kernel has finite target support, a
genuine L2 Schur action, and an exact basis-square sum on counted-plane L2.
No identification with the original global heat family is assumed. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort.UHG.L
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

theorem complexFibreFrozenCorrectedCountedSchur_ae_eq_integral
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) (f : Lp ℂ 2 μ) :
    ((complexFibreFrozenCorrectedCountedSchur 𝔛 P A H ED t ht htτ).operator f :
        (P.frames × ℂ) → ℂ) =ᵐ[μ] fun x => ∫ y, Hcorr t x y * f y ∂μ := by
  have h := (complexFibreFrozenCorrectedCountedSchur 𝔛 P A H ED t ht htτ).coeFn_toL2 f
  simpa only [complexFibreFrozenCorrectedCountedSchur_kernel] using h

theorem complexFibreFrozenCorrectedCountedSchur_basis_square_sum
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ)
    {ι : Type*} [Countable ι] (e : HilbertBasis ι ℂ (Lp ℂ 2 μ)) :
    HasSum (fun i => ‖(complexFibreFrozenCorrectedCountedSchur 𝔛 P A H ED t ht htτ).operator (e i)‖^2)
        (∫ z : (P.frames × ℂ) × (P.frames × ℂ), ‖Hcorr t z.1 z.2‖^2 ∂(μ).prod μ) ∧
      (∑' i, ‖(complexFibreFrozenCorrectedCountedSchur 𝔛 P A H ED t ht htτ).operator (e i)‖^2) ≤
        complexFibreFrozenCorrectedCountedSquareBound 𝔛 P A H ED t := by
  obtain ⟨hi,hbound⟩ := complexFibreFrozenCorrectedCountedKernel_memLp_two_and_square_bound
    𝔛 P A H ED t ht htτ
  have hi' : MemLp (Function.uncurry
      (complexFibreFrozenCorrectedCountedSchur 𝔛 P A H ED t ht htτ).kernel) 2 ((μ).prod μ) := by
    rwa [complexFibreFrozenCorrectedCountedSchur_kernel]
  have hs := (complexFibreFrozenCorrectedCountedSchur 𝔛 P A H ED t ht htτ).hasSum_operator_norm_sq e hi'
  rw [complexFibreFrozenCorrectedCountedSchur_kernel] at hs
  refine ⟨hs,?_⟩
  rw [hs.tsum_eq]
  exact hbound

end ArithCoh.Archimedean.AtlasPort.UHG.L