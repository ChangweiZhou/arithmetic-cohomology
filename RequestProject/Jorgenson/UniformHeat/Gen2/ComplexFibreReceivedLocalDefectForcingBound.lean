module

public import RequestProject.Archimedean.ComplexFibreContinuousReceivingCoefficient
public import RequestProject.Archimedean.ChartHeatLocalVolterraMultiplierDefect
public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedForcingBound
public import RequestProject.Archimedean.ComplexFibreReceivedLocalDefectForcingBound
public import RequestProject.Jorgenson.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenCorrectedForcingBound
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenCorrectedKernelUniformMass
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenResidualResolvent

/-! The literal received local multiplier-defect kernel. Its finite chart
multiplier constants and the actual separated local residual bound give a
uniform half-power forcing estimate. The genuine counted heat mass bound
then gives a square-root estimate for its literal space-time convolution.
Operator/kernel identification is a separate assertion. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Metric
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean.UHG.L

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance receivedLocalDefectForcingPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (ED : FrozenEnvelopeData C σ hSmooth L P A H)

local instance receivedLocalDefectForcingIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "Hcorr" => complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P A H
local notation "τglobal" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H ED
local notation "M" => complexFibreFrozenCorrectedKernelMassConstant C σ hSmooth L P A H ED

theorem exists_complexFibreReceivedLocalDefectKernel_forcing_bound (j : P.frames)
    (ψ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))
    (hψ : ∀ z, ‖ψ z‖ ≤ 1) {d : ℝ} (hd : 0 < d) :
    ∃ τ > 0, τ ≤ 1 ∧ ∃ N ≥ 0, ∀ y : ℂ,
      (∀ z ∈ ball y d, ψ z = 1) → ∀ t > 0, t ≤ τ → t ≤ τglobal →
        ∀ x : P.frames × ℂ,
          (‖∫ s in Ioo 0 t, ∫ z,
            Hcorr (t - s) x z * complexFibreReceivedLocalDefectKernel C σ hSmooth L P A H j ψ s z y ∂μ‖ ≤
              2 * M * N * Real.sqrt t) ∧
          (∀ a : ℂ, ‖a‖ ≤ 1 →
            ‖∫ s in Ioo 0 t, ∫ z,
              Hcorr (t - s) x z *
                (complexFibreReceivedLocalDefectKernel C σ hSmooth L P A H j ψ s z y * a) ∂μ‖ ≤
                  2 * M * N * Real.sqrt t) := by
  obtain ⟨τ, hτ, hτ1, N, hN, hF⟩ :=
    exists_complexFibreReceivedLocalDefectKernel_halfPower_bound C σ hSmooth L P A H j ψ hψ hd
  refine ⟨τ, hτ, hτ1, N, hN, ?_⟩
  intro y hflat t ht htτ htglobal x
  constructor
  · exact complexFibreFrozenCorrectedCountedKernel_forcing_halfPower_bound
      C σ hSmooth L P A H ED
      (fun s z => complexFibreReceivedLocalDefectKernel C σ hSmooth L P A H j ψ s z y)
      hN ht htglobal (fun s hs z => hF y hflat s hs.1 (hs.2.le.trans htτ) z) x
  · intro a ha
    apply complexFibreFrozenCorrectedCountedKernel_forcing_halfPower_bound
      C σ hSmooth L P A H ED
      (fun s z => complexFibreReceivedLocalDefectKernel C σ hSmooth L P A H j ψ s z y * a)
      hN ht htglobal _ x
    intro s hs z
    exact (complexFibreReceivedLocalDefectKernel_mul_source_norm_le
      C σ hSmooth L P A H j ψ s z y a ha).trans
      (hF y hflat s hs.1 (hs.2.le.trans htτ) z)


/-! ### Hypothesis-form variants (explicit time windows) -/

theorem receivedLocalDefectKernel_halfPower_bound_hf (j : P.frames)
    (ψ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ)) {d : ℝ}
    (b : P.frames → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hcoeff : ∀ i (f : ℂ → ℂ) (x : ℂ),
      ‖complexFibreContinuousReceivingCoefficient C σ hSmooth L P i j
        (complexFibrePartitionLargerTargetCutoff C σ hSmooth L P j) f x‖ ≤
        b i * ‖f (((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j.val)) x)‖)
    {τ K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hdef : ∀ y : ℂ, (∀ z ∈ ball y d, ψ z = 1) → ∀ t > 0, t ≤ τ → ∀ x : ℂ,
      ‖chartHeatLocalVolterraMultiplierDefect (A.weight j.val) (H.weight j.val)
        (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ t x y‖ ≤
        K₀ / Real.sqrt t) :
    ∀ y : ℂ, (∀ z ∈ ball y d, ψ z = 1) → ∀ t > 0, t ≤ τ → ∀ x : P.frames × ℂ,
      ‖complexFibreReceivedLocalDefectKernel C σ hSmooth L P A H j ψ t x y‖ ≤
        ((∑ i, b i) * K₀) / Real.sqrt t := by
  classical
  intro y hflat t ht htτ x
  let F : ℂ → ℂ := fun z => chartHeatLocalVolterraMultiplierDefect (A.weight j.val) (H.weight j.val)
    (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ t z y
  let T := (complexFibreLineFrameChart C σ hSmooth L x.1.val).symm.trans
    (complexFibreLineFrameChart C σ hSmooth L j.val)
  calc
    _ ≤ b x.1 * ‖F (T x.2)‖ := hcoeff x.1 F x.2
    _ ≤ b x.1 * (K₀ / Real.sqrt t) :=
      mul_le_mul_of_nonneg_left (hdef y hflat t ht htτ (T x.2)) (hb x.1)
    _ ≤ (∑ i, b i) * (K₀ / Real.sqrt t) :=
      mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun i _ => hb i) (Finset.mem_univ x.1))
        (div_nonneg hK₀ (Real.sqrt_nonneg _))
    _ = ((∑ i, b i) * K₀) / Real.sqrt t := by ring


theorem receivedLocalDefectKernel_forcing_bound_hf (j : P.frames)
    (ψ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))
    {d : ℝ} {τ N : ℝ} (hN : 0 ≤ N)
    (hF : (∀ y : ℂ, (∀ z ∈ ball y d, ψ z = 1) → ∀ t > 0, t ≤ τ → ∀ x : P.frames × ℂ, ‖complexFibreReceivedLocalDefectKernel C σ hSmooth L P A H j ψ t x y‖ ≤ N / Real.sqrt t)) :
    ∀ y : ℂ,
      (∀ z ∈ ball y d, ψ z = 1) → ∀ t > 0, t ≤ τ → t ≤ τglobal →
        ∀ x : P.frames × ℂ,
          (‖∫ s in Ioo 0 t, ∫ z,
            Hcorr (t - s) x z * complexFibreReceivedLocalDefectKernel C σ hSmooth L P A H j ψ s z y ∂μ‖ ≤
              2 * M * N * Real.sqrt t) ∧
          (∀ a : ℂ, ‖a‖ ≤ 1 →
            ‖∫ s in Ioo 0 t, ∫ z,
              Hcorr (t - s) x z *
                (complexFibreReceivedLocalDefectKernel C σ hSmooth L P A H j ψ s z y * a) ∂μ‖ ≤
                  2 * M * N * Real.sqrt t) := by
  intro y hflat t ht htτ htglobal x
  constructor
  · exact complexFibreFrozenCorrectedCountedKernel_forcing_halfPower_bound
      C σ hSmooth L P A H ED
      (fun s z => complexFibreReceivedLocalDefectKernel C σ hSmooth L P A H j ψ s z y)
      hN ht htglobal (fun s hs z => hF y hflat s hs.1 (hs.2.le.trans htτ) z) x
  · intro a ha
    apply complexFibreFrozenCorrectedCountedKernel_forcing_halfPower_bound
      C σ hSmooth L P A H ED
      (fun s z => complexFibreReceivedLocalDefectKernel C σ hSmooth L P A H j ψ s z y * a)
      hN ht htglobal _ x
    intro s hs z
    exact (complexFibreReceivedLocalDefectKernel_mul_source_norm_le
      C σ hSmooth L P A H j ψ s z y a ha).trans
      (hF y hflat s hs.1 (hs.2.le.trans htτ) z)

end ArithCoh.Archimedean.UHG.L