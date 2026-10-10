module

public import RequestProject.Archimedean.ComplexFibreFrozenVolterraRemainder
public import RequestProject.Archimedean.ComplexFibreFrozenCountedSquareIntegrability
public import RequestProject.Archimedean.HeatKernelCorrectedSchurSquare

/-! The actual corrected counted kernel has finite target support, a
genuine L2 Schur action, and an exact basis-square sum on counted-plane L2.
No identification with the original global heat family is assumed. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance correctedCountedSquarePointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local instance correctedCountedSquareIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "Q" => complexFibreFrozenCountedChartKernel C σ hSmooth L P A
local notation "E" => complexFibreFrozenResidualCountedChartKernel C σ hSmooth L P A H
local notation "B" => complexFibreFrozenChartEnvelopeConstant C σ hSmooth L P A H
local notation "b" => complexFibreFrozenResidualEnvelopeConstant C σ hSmooth L P A H
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H
local notation "D" => complexFibreFrozenCountedTargetSupport C σ hSmooth L P
local notation "Hcorr" => complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P A H

theorem complexFibreFrozenCorrectedCountedKernel_target_zero
    (t : ℝ) {x : P.frames × ℂ} (hx : x ∉ D) (y : P.frames × ℂ) :
    Hcorr t x y = 0 :=
  measureHeatCorrectedKernel_target_zero μ Q E
    (fun s z => complexFibreFrozenCountedChartKernel_target_zero C σ hSmooth L P A s hx z) t y

def complexFibreFrozenCorrectedCountedSchur (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    L2SchurKernel μ μ :=
  measureHeatCorrectedSchurKernel μ
    (complexFibreFrozenChartEnvelopeConstant_pos C σ hSmooth L P A H).le
    (complexFibreFrozenResidualEnvelopeConstant_pos C σ hSmooth L P A H).le
    (complexFibreFrozenCounted_envelope C σ hSmooth L P A H)
    (complexFibreFrozenResidualCounted_envelope C σ hSmooth L P A H)
    ht (htτ.trans (complexFibreFrozenResidualResolventTime_le_one C σ hSmooth L P A H))
    (lt_of_le_of_lt (complexFibreFrozenResidualResolventTime_small C σ hSmooth L P A H t htτ)
      (by norm_num))

theorem complexFibreFrozenCorrectedCountedSchur_kernel
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    (complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H t ht htτ).kernel = Hcorr t :=
  measureHeatCorrectedSchurKernel_kernel μ _ _ _ _ _ _ _

theorem complexFibreFrozenCorrectedCountedSchur_ae_eq_integral
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) (f : Lp ℂ 2 μ) :
    ((complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H t ht htτ).operator f :
        (P.frames × ℂ) → ℂ) =ᵐ[μ] fun x => ∫ y, Hcorr t x y * f y ∂μ := by
  have h := (complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H t ht htτ).coeFn_toL2 f
  simpa only [complexFibreFrozenCorrectedCountedSchur_kernel] using h

def complexFibreFrozenCorrectedCountedSquareBound (t : ℝ) : ℝ :=
  ((B/t + (4*B*b / Real.sqrt t) * (1 - 2*Real.pi*b*Real.sqrt t)⁻¹) *
    (B + (2*B*b*Real.sqrt t) * (1 - 2*Real.pi*b*Real.sqrt t)⁻¹)) * (μ).real D

theorem complexFibreFrozenCorrectedCountedKernel_memLp_two_and_square_bound
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    MemLp (Function.uncurry (Hcorr t)) 2 ((μ).prod μ) ∧
      (∫ z : (P.frames × ℂ) × (P.frames × ℂ), ‖Hcorr t z.1 z.2‖^2 ∂(μ).prod μ) ≤
        complexFibreFrozenCorrectedCountedSquareBound C σ hSmooth L P A H t :=
  measureHeatCorrectedKernel_memLp_two_of_finite_target_support μ
    (complexFibreFrozenChartEnvelopeConstant_pos C σ hSmooth L P A H).le
    (complexFibreFrozenResidualEnvelopeConstant_pos C σ hSmooth L P A H).le
    (complexFibreFrozenCounted_envelope C σ hSmooth L P A H)
    (complexFibreFrozenResidualCounted_envelope C σ hSmooth L P A H)
    ht (htτ.trans (complexFibreFrozenResidualResolventTime_le_one C σ hSmooth L P A H))
    (lt_of_le_of_lt (complexFibreFrozenResidualResolventTime_small C σ hSmooth L P A H t htτ)
      (by norm_num))
    (complexFibreFrozenCountedTargetSupport_measurable C σ hSmooth L P)
    (complexFibreFrozenCountedTargetSupport_measure_ne_top C σ hSmooth L P)
    (fun x hx s z => complexFibreFrozenCountedChartKernel_target_zero C σ hSmooth L P A s hx z)

theorem complexFibreFrozenCorrectedCountedSchur_basis_square_sum
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ)
    {ι : Type*} [Countable ι] (e : HilbertBasis ι ℂ (Lp ℂ 2 μ)) :
    HasSum (fun i => ‖(complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H t ht htτ).operator (e i)‖^2)
        (∫ z : (P.frames × ℂ) × (P.frames × ℂ), ‖Hcorr t z.1 z.2‖^2 ∂(μ).prod μ) ∧
      (∑' i, ‖(complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H t ht htτ).operator (e i)‖^2) ≤
        complexFibreFrozenCorrectedCountedSquareBound C σ hSmooth L P A H t := by
  obtain ⟨hi,hbound⟩ := complexFibreFrozenCorrectedCountedKernel_memLp_two_and_square_bound
    C σ hSmooth L P A H t ht htτ
  have hi' : MemLp (Function.uncurry
      (complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H t ht htτ).kernel) 2 ((μ).prod μ) := by
    rwa [complexFibreFrozenCorrectedCountedSchur_kernel]
  have hs := (complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H t ht htτ).hasSum_operator_norm_sq e hi'
  rw [complexFibreFrozenCorrectedCountedSchur_kernel] at hs
  refine ⟨hs,?_⟩
  rw [hs.tsum_eq]
  exact hbound

end ArithCoh.Archimedean
