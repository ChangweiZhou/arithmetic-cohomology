module

public import RequestProject.Archimedean.ComplexFibreFrozenVolterraRemainder
public import RequestProject.Archimedean.ComplexFibreFrozenCountedSquareIntegrability
public import RequestProject.Archimedean.HeatKernelCorrectedSchurSquare
public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenResidualResolvent

/-! The actual corrected counted kernel has finite target support, a
genuine L2 Schur action, and an exact basis-square sum on counted-plane L2.
No identification with the original global heat family is assumed. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.UHG.L

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance correctedCountedSquarePointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (ED : FrozenEnvelopeData C σ hSmooth L P A H)

local instance correctedCountedSquareIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "Q" => complexFibreFrozenCountedChartKernel C σ hSmooth L P A
local notation "E" => complexFibreFrozenResidualCountedChartKernel C σ hSmooth L P A H
local notation "B" => ED.B
local notation "b" => ED.b
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H ED
local notation "D" => complexFibreFrozenCountedTargetSupport C σ hSmooth L P
local notation "Hcorr" => complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P A H

theorem complexFibreFrozenCorrectedCountedSchur_ae_eq_integral
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) (f : Lp ℂ 2 μ) :
    ((complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H ED t ht htτ).operator f :
        (P.frames × ℂ) → ℂ) =ᵐ[μ] fun x => ∫ y, Hcorr t x y * f y ∂μ := by
  have h := (complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H ED t ht htτ).coeFn_toL2 f
  simpa only [complexFibreFrozenCorrectedCountedSchur_kernel] using h

theorem complexFibreFrozenCorrectedCountedSchur_basis_square_sum
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ)
    {ι : Type*} [Countable ι] (e : HilbertBasis ι ℂ (Lp ℂ 2 μ)) :
    HasSum (fun i => ‖(complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H ED t ht htτ).operator (e i)‖^2)
        (∫ z : (P.frames × ℂ) × (P.frames × ℂ), ‖Hcorr t z.1 z.2‖^2 ∂(μ).prod μ) ∧
      (∑' i, ‖(complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H ED t ht htτ).operator (e i)‖^2) ≤
        complexFibreFrozenCorrectedCountedSquareBound C σ hSmooth L P A H ED t := by
  obtain ⟨hi,hbound⟩ := complexFibreFrozenCorrectedCountedKernel_memLp_two_and_square_bound
    C σ hSmooth L P A H ED t ht htτ
  have hi' : MemLp (Function.uncurry
      (complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H ED t ht htτ).kernel) 2 ((μ).prod μ) := by
    rwa [complexFibreFrozenCorrectedCountedSchur_kernel]
  have hs := (complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H ED t ht htτ).hasSum_operator_norm_sq e hi'
  rw [complexFibreFrozenCorrectedCountedSchur_kernel] at hs
  refine ⟨hs,?_⟩
  rw [hs.tsum_eq]
  exact hbound

end ArithCoh.Archimedean.UHG.L