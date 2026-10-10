module

public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedKernelWeightZero
public import RequestProject.Archimedean.ComplexFibrePartitionHeatDiskMultipliers
public import RequestProject.Archimedean.ComplexFibreIntegratedHeatDiagonalTrace

/-! Exact finite localization of the actual corrected diagonal. The receiving
partition factor annihilates a row wherever its zero-extended coordinate
weight vanishes, including outside the chart target. Smooth disk multipliers
therefore partition the diagonal without division by that weight. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance partitionHeatTraceLocalizationPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local instance partitionHeatTraceLocalizationIndexMeasurable : MeasurableSpace P.frames := ⊤

local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "Q" => complexFibreFrozenCountedChartKernel C σ hSmooth L P A
local notation "E" => complexFibreFrozenResidualCountedChartKernel C σ hSmooth L P A H
local notation "Hcorr" => complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P A H
local notation "ρ" => complexFibrePartitionComplexWeightTest C σ hSmooth L P
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H

theorem complexFibreFrozenCorrectedCountedKernel_eq_zero_of_chartWeight_eq_zero
    (i : P.frames) {x : ℂ}
    (hx : complexFibrePartitionChartWeight C σ hSmooth L P i x = 0)
    (t : ℝ) (y : P.frames × ℂ) : Hcorr t (i,x) y = 0 := by
  classical
  by_cases hxt : x ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target
  · have hw : P.weight i ((complexFibreLineFrameChart C σ hSmooth L i.val).symm x) = 0 :=
      (complexFibrePartitionChartWeight_apply C σ hSmooth L P i hxt).symm.trans hx
    exact complexFibreFrozenCorrectedCountedKernel_eq_zero_of_weight_eq_zero
      C σ hSmooth L P A H i hw t y
  · have hQ (s : ℝ) (z : P.frames × ℂ) : Q s (i,x) z = 0 := by
      have ho : x ∉ ((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L z.1.val)).source := fun hz => hxt hz.1
      change complexFibreFrozenChartKernel C σ hSmooth L P A i z.1 s x z.2 = 0
      simp only [complexFibreFrozenChartKernel,complexFibreChartKernelTransport,if_neg ho]
    change measureHeatCorrectedKernel μ Q E t (i,x) y = 0
    simp only [measureHeatCorrectedKernel,measureHeatParametrixTerm,
      measureHeatConvolution,spatialKernelCompose,hQ,zero_mul,integral_zero,tsum_zero,sub_zero]

theorem complexFibreFrozenCorrectedCountedKernel_eq_zero_of_complexWeightTest_eq_zero
    (i : P.frames) {x : ℂ} (hx : ρ i x = 0) (t : ℝ) (y : P.frames × ℂ) :
    Hcorr t (i,x) y = 0 := by
  have hw : complexFibrePartitionChartWeight C σ hSmooth L P i x = 0 := by
    change (complexFibrePartitionChartWeight C σ hSmooth L P i x : ℂ) = 0 at hx
    exact_mod_cast hx
  exact complexFibreFrozenCorrectedCountedKernel_eq_zero_of_chartWeight_eq_zero
    C σ hSmooth L P A H i hw t y

theorem complexFibreFrozenCorrectedCountedKernel_partition_multipliers
    (i : P.frames) {ι : Type*} [Fintype ι] (α : ι → ℂ → ℝ)
    (hsum : ∀ z ∈ tsupport (ρ i : ℂ → ℂ), (∑ j, α j z) = 1)
    (t : ℝ) (x : ℂ) (y : P.frames × ℂ) :
    Hcorr t (i,x) y = ∑ j, (α j x : ℂ) * Hcorr t (i,x) y := by
  classical
  by_cases hx : ρ i x = 0
  · rw [complexFibreFrozenCorrectedCountedKernel_eq_zero_of_complexWeightTest_eq_zero
      C σ hSmooth L P A H i hx t y]
    simp only [mul_zero,Finset.sum_const_zero]
  · have hα : (∑ j, (α j x : ℂ)) = 1 := by
      exact_mod_cast hsum x (subset_tsupport _ (Function.mem_support.mpr hx))
    rw [← Finset.sum_mul,hα,one_mul]

theorem complexFibreFrozenCorrectedCountedKernel_chart_diagonal_integrable
    (i : P.frames) {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) :
    Integrable (fun z : ℂ => Hcorr t (i,z) (i,z)) := by
  have hf := (complexFibreIntegratedHeatReal_spectral_sum_diagonal_integral
    C σ hSmooth L P A H ht htτ).1
  change Integrable (fun p : P.frames × ℂ => Hcorr t p p)
    ((Measure.count : Measure P.frames).prod (volume : Measure ℂ)) at hf
  exact (Measure.ae_count_iff.mp hf.prod_right_ae) i

theorem complexFibreFrozenCorrectedCountedKernel_chart_diagonal_partition_integral
    (i : P.frames) {ι : Type*} [Fintype ι] (U : ι → Opens ℂ)
    (α : ∀ j, 𝓓(U j,ℝ)) (hα : ∀ j z, α j z ∈ Icc (0 : ℝ) 1)
    (hsum : ∀ z ∈ tsupport (ρ i : ℂ → ℂ), (∑ j, α j z) = 1)
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) :
    (∀ j, Integrable (fun z : ℂ => (α j z : ℂ) * Hcorr t (i,z) (i,z))) ∧
      (∫ z : ℂ, Hcorr t (i,z) (i,z)) =
        ∑ j, ∫ z : ℂ, (α j z : ℂ) * Hcorr t (i,z) (i,z) := by
  classical
  have hf := complexFibreFrozenCorrectedCountedKernel_chart_diagonal_integrable
    C σ hSmooth L P A H i ht htτ
  have hi (j : ι) : Integrable (fun z : ℂ => (α j z : ℂ) * Hcorr t (i,z) (i,z)) := by
    refine hf.bdd_mul (c := 1) ?_ ?_
    · exact (Complex.continuous_ofReal.comp (α j).contDiff.continuous).aestronglyMeasurable
    · exact ae_of_all _ (fun z => by
        simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hα j z).1]
          using (hα j z).2)
  refine ⟨hi,?_⟩
  calc
    (∫ z : ℂ, Hcorr t (i,z) (i,z)) =
        ∫ z : ℂ, ∑ j, (α j z : ℂ) * Hcorr t (i,z) (i,z) :=
      integral_congr_ae (ae_of_all _ fun z =>
        complexFibreFrozenCorrectedCountedKernel_partition_multipliers
          C σ hSmooth L P A H i (fun j => α j) hsum t z (i,z))
    _ = ∑ j, ∫ z : ℂ, (α j z : ℂ) * Hcorr t (i,z) (i,z) :=
      integral_finset_sum _ (fun j _ => hi j)

end ArithCoh.Archimedean
