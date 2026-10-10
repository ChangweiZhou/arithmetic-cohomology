module

public import RequestProject.Archimedean.ComplexFibreCutoffLocalKernelComparison
public import RequestProject.Archimedean.ComplexFibrePartitionHeatTraceLocalization

/-! The true localized global diagonal differs from the selected local
full-Volterra diagonal by a uniform square-root error. The single receiving
partition factor is retained as eta = alpha times rho. At its zeros, the
actual global row vanishes, so no division by a partition weight occurs. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter Metric
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance cutoffLocalDiagonalComparisonPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (j : P.frames)
  (ψ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))
  (hψ : ∀ z, ‖ψ z‖ ≤ 1)
  (β : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))
  (hβ : ∀ z, ‖β z‖ ≤ 1)
  (α : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))
  (hα : ∀ z, ‖α z‖ ≤ 1)
  (η : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℂ))

local instance cutoffLocalDiagonalComparisonIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "μ₀" => finiteChartPlaneMeasure P.frames
local notation "Hk" => complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P A H
local notation "τg" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H
local notation "τl" => chartHeatLocalResidualResolventTime (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ
local notation "Klocal" => measureHeatCorrectedKernel volume (chartHeatLocalizedFirstKernel (A.weight j.val) ψ)
  (chartHeatLocalizedFullResidual (A.weight j.val) (H.weight j.val)
    (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ)
local notation "Fk" => complexFibreReceivedLocalDefectKernel C σ hSmooth L P A H j ψ
local notation "ρ" => complexFibrePartitionChartWeight C σ hSmooth L P j
local notation "ψg" => complexFibrePartitionTargetCutoff C σ hSmooth L P j
local notation "Mass" => complexFibreFrozenCorrectedKernelMassConstant C σ hSmooth L P A H

include hβ hα in
theorem exists_complexFibreCutoffLocalDiagonalComparison
    (hη : ∀ x, η x = (α x : ℂ) * (ρ x : ℂ))
    (hψsupport : tsupport ψ ⊆ tsupport ψg)
    (hglobal : ∀ y ∈ tsupport β, ψg y = 1)
    (hβη : ∀ x ∈ tsupport η, β x = 1)
    {d : ℝ} (hd : 0 < d) (hflat : ∀ y ∈ tsupport β, ∀ z ∈ ball y d, ψ z = 1) :
    ∃ τ > 0, τ ≤ τl ∧ τ ≤ τg ∧ ∃ B ≥ 0, ∀ t > 0, t ≤ τ →
      (∀ x : ℂ, ‖(α x : ℂ) * Hk t (j,x) (j,x) - η x * Klocal t x x‖ ≤ B * Real.sqrt t) ∧
      (∀ x : ℂ, x ∉ tsupport α →
        (α x : ℂ) * Hk t (j,x) (j,x) - η x * Klocal t x x = 0) := by
  classical
  obtain ⟨Tc,hTc,hTcl,hcmp⟩ := exists_complexFibreCutoffLocalKernelComparison
    C σ hSmooth L P A H j ψ hψ β hβ hψsupport hglobal hd hflat
  obtain ⟨Tf,hTf,hTf1,N,hN,hbound⟩ := exists_complexFibreReceivedLocalDefectKernel_forcing_bound
    C σ hSmooth L P A H j ψ hψ hd
  let τ := min Tc (min Tf τg)
  have hτ : 0 < τ := lt_min hTc (lt_min hTf
    (complexFibreFrozenResidualResolventTime_pos C σ hSmooth L P A H))
  have hτl : τ ≤ τl := (min_le_left _ _).trans hTcl
  have hτg : τ ≤ τg := (min_le_right _ _).trans (min_le_right _ _)
  have hB : 0 ≤ 2 * Mass * N := mul_nonneg
    (mul_nonneg (by norm_num) (complexFibreFrozenCorrectedKernelMassConstant_nonneg C σ hSmooth L P A H)) hN
  refine ⟨τ,hτ,hτl,hτg,2*Mass*N,hB,?_⟩
  intro t ht htτ
  have htc : t ≤ Tc := htτ.trans (min_le_left _ _)
  have htf : t ≤ Tf := htτ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htg : t ≤ τg := htτ.trans hτg
  constructor
  · intro x
    by_cases hηx : η x = 0
    · have hp : (α x : ℂ) * (ρ x : ℂ) = 0 := (hη x).symm.trans hηx
      have hz : (α x : ℂ) * Hk t (j,x) (j,x) - η x * Klocal t x x = 0 := by
        rcases mul_eq_zero.mp hp with ha | hr
        · simp only [ha,hηx,zero_mul,sub_self]
        · have hr₀ : ρ x = 0 := by exact_mod_cast hr
          rw [complexFibreFrozenCorrectedCountedKernel_eq_zero_of_chartWeight_eq_zero
            C σ hSmooth L P A H j hr₀ t (j,x),hηx]
          simp only [mul_zero,zero_mul,sub_self]
      rw [hz,norm_zero]
      exact mul_nonneg hB (Real.sqrt_nonneg _)
    · have hxη : x ∈ tsupport η := subset_tsupport _ (Function.mem_support.mpr hηx)
      have hβx : β x = 1 := hβη x hxη
      have hxβ : x ∈ tsupport β := subset_tsupport _ (Function.mem_support.mpr (by rw [hβx]; norm_num))
      let I : ℂ := ∫ s in Ioo 0 t, ∫ z, Hk (t-s) (j,x) z * Fk s z x ∂μ₀
      have hc : (ρ x : ℂ) * Klocal t x x = Hk t (j,x) (j,x) + I := by
        have h := hcmp t ht htc htg j x x
        simpa only [complexFibreReceivedLocalCorrectedKernel_self C σ hSmooth L P A H j ψ
          hψsupport,hβx,Complex.ofReal_one,mul_one] using h
      have he : (α x : ℂ) * Hk t (j,x) (j,x) - η x * Klocal t x x = -(α x : ℂ) * I := by
        rw [hη x]
        calc
          _ = (α x : ℂ) * (Hk t (j,x) (j,x) - (ρ x : ℂ) * Klocal t x x) := by ring
          _ = _ := by rw [hc]; ring
      have hαc : ‖(α x : ℂ)‖ ≤ 1 := by simpa only [Complex.norm_real] using hα x
      rw [he,norm_mul,norm_neg]
      exact (mul_le_of_le_one_left (norm_nonneg I) hαc).trans
        (hbound x (hflat x hxβ) t ht htf htg (j,x)).1
  · intro x hx
    have ha : α x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp only [ha,Complex.ofReal_zero,hη x,zero_mul,sub_self]

end ArithCoh.Archimedean
