module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenVolterraRemainder
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenCountedSquareIntegrability
public import RequestProject.Archimedean.HeatKernelCorrectedSchurSquare

/-! The actual corrected counted kernel has finite target support, a
genuine L2 Schur action, and an exact basis-square sum on counted-plane L2.
No identification with the original global heat family is assumed. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

local instance correctedCountedSquareIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "Q" => complexFibreFrozenCountedChartKernel 𝔛 P A
local notation "E" => complexFibreFrozenResidualCountedChartKernel 𝔛 P A H
local notation "B" => complexFibreFrozenChartEnvelopeConstant 𝔛 P A H
local notation "b" => complexFibreFrozenResidualEnvelopeConstant 𝔛 P A H
local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H
local notation "D" => complexFibreFrozenCountedTargetSupport 𝔛 P
local notation "Hcorr" => complexFibreFrozenCorrectedCountedKernel 𝔛 P A H

theorem complexFibreFrozenCorrectedCountedKernel_target_zero
    (t : ℝ) {x : P.frames × ℂ} (hx : x ∉ D) (y : P.frames × ℂ) :
    Hcorr t x y = 0 :=
  measureHeatCorrectedKernel_target_zero μ Q E
    (fun s z => complexFibreFrozenCountedChartKernel_target_zero 𝔛 P A s hx z) t y

def complexFibreFrozenCorrectedCountedSchur (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    L2SchurKernel μ μ :=
  measureHeatCorrectedSchurKernel μ
    (complexFibreFrozenChartEnvelopeConstant_pos 𝔛 P A H).le
    (complexFibreFrozenResidualEnvelopeConstant_pos 𝔛 P A H).le
    (complexFibreFrozenCounted_envelope 𝔛 P A H)
    (complexFibreFrozenResidualCounted_envelope 𝔛 P A H)
    ht (htτ.trans (complexFibreFrozenResidualResolventTime_le_one 𝔛 P A H))
    (lt_of_le_of_lt (complexFibreFrozenResidualResolventTime_small 𝔛 P A H t htτ)
      (by norm_num))

theorem complexFibreFrozenCorrectedCountedSchur_kernel
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    (complexFibreFrozenCorrectedCountedSchur 𝔛 P A H t ht htτ).kernel = Hcorr t :=
  measureHeatCorrectedSchurKernel_kernel μ _ _ _ _ _ _ _

theorem complexFibreFrozenCorrectedCountedSchur_ae_eq_integral
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) (f : Lp ℂ 2 μ) :
    ((complexFibreFrozenCorrectedCountedSchur 𝔛 P A H t ht htτ).operator f :
        (P.frames × ℂ) → ℂ) =ᵐ[μ] fun x => ∫ y, Hcorr t x y * f y ∂μ := by
  have h := (complexFibreFrozenCorrectedCountedSchur 𝔛 P A H t ht htτ).coeFn_toL2 f
  simpa only [complexFibreFrozenCorrectedCountedSchur_kernel] using h

def complexFibreFrozenCorrectedCountedSquareBound (t : ℝ) : ℝ :=
  ((B/t + (4*B*b / Real.sqrt t) * (1 - 2*Real.pi*b*Real.sqrt t)⁻¹) *
    (B + (2*B*b*Real.sqrt t) * (1 - 2*Real.pi*b*Real.sqrt t)⁻¹)) * (μ).real D

theorem complexFibreFrozenCorrectedCountedKernel_memLp_two_and_square_bound
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    MemLp (Function.uncurry (Hcorr t)) 2 ((μ).prod μ) ∧
      (∫ z : (P.frames × ℂ) × (P.frames × ℂ), ‖Hcorr t z.1 z.2‖^2 ∂(μ).prod μ) ≤
        complexFibreFrozenCorrectedCountedSquareBound 𝔛 P A H t :=
  measureHeatCorrectedKernel_memLp_two_of_finite_target_support μ
    (complexFibreFrozenChartEnvelopeConstant_pos 𝔛 P A H).le
    (complexFibreFrozenResidualEnvelopeConstant_pos 𝔛 P A H).le
    (complexFibreFrozenCounted_envelope 𝔛 P A H)
    (complexFibreFrozenResidualCounted_envelope 𝔛 P A H)
    ht (htτ.trans (complexFibreFrozenResidualResolventTime_le_one 𝔛 P A H))
    (lt_of_le_of_lt (complexFibreFrozenResidualResolventTime_small 𝔛 P A H t htτ)
      (by norm_num))
    (complexFibreFrozenCountedTargetSupport_measurable 𝔛 P)
    (complexFibreFrozenCountedTargetSupport_measure_ne_top 𝔛 P)
    (fun x hx s z => complexFibreFrozenCountedChartKernel_target_zero 𝔛 P A s hx z)

theorem complexFibreFrozenCorrectedCountedSchur_basis_square_sum
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ)
    {ι : Type*} [Countable ι] (e : HilbertBasis ι ℂ (Lp ℂ 2 μ)) :
    HasSum (fun i => ‖(complexFibreFrozenCorrectedCountedSchur 𝔛 P A H t ht htτ).operator (e i)‖^2)
        (∫ z : (P.frames × ℂ) × (P.frames × ℂ), ‖Hcorr t z.1 z.2‖^2 ∂(μ).prod μ) ∧
      (∑' i, ‖(complexFibreFrozenCorrectedCountedSchur 𝔛 P A H t ht htτ).operator (e i)‖^2) ≤
        complexFibreFrozenCorrectedCountedSquareBound 𝔛 P A H t := by
  obtain ⟨hi,hbound⟩ := complexFibreFrozenCorrectedCountedKernel_memLp_two_and_square_bound
    𝔛 P A H t ht htτ
  have hi' : MemLp (Function.uncurry
      (complexFibreFrozenCorrectedCountedSchur 𝔛 P A H t ht htτ).kernel) 2 ((μ).prod μ) := by
    rwa [complexFibreFrozenCorrectedCountedSchur_kernel]
  have hs := (complexFibreFrozenCorrectedCountedSchur 𝔛 P A H t ht htτ).hasSum_operator_norm_sq e hi'
  rw [complexFibreFrozenCorrectedCountedSchur_kernel] at hs
  refine ⟨hs,?_⟩
  rw [hs.tsum_eq]
  exact hbound

end ArithCoh.Archimedean.AtlasPort