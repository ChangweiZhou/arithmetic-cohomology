module

public import RequestProject.Archimedean.ComplexFibreCutoffLocalCountedComparison
public import RequestProject.Archimedean.ComplexFibreReceivedLocalCorrectedColumns
public import RequestProject.Archimedean.ComplexFibreReceivedLocalDefectHeatFubini

/-! The actual local/global operator comparison is expressed by genuine
source-column Bochner integrals after one source cutoff. Both initial
multipliers cancel on that support, and time/source Fubini is derived from
the actual separated half-power column bound. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter Metric
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance cutoffLocalColumnComparisonPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (j : P.frames)
  (ψ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))
  (hψ : ∀ z, ‖ψ z‖ ≤ 1)
  (β : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))
  (hβ : ∀ z, ‖β z‖ ≤ 1)

local instance cutoffLocalColumnComparisonIndexMeasurable : MeasurableSpace P.frames := ⊤
local instance cutoffLocalColumnComparisonIndexDecidable : DecidableEq P.frames := Classical.decEq _
local notation "X" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "U" => finiteChartPlaneL2FromArray P.frames
local notation "Co" => complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
local notation "R" => complexFibreFrozenResidualReceivingMap C σ hSmooth L P A H j
local notation "Heat" => complexFibreIntegratedHeatReal C σ hSmooth L P A H
local notation "Schur" => complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H
local notation "τg" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H
local notation "τl" => chartHeatLocalResidualResolventTime (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ
local notation "Kcol" => complexFibreReceivedLocalCorrectedColumn C σ hSmooth L P A H j ψ hψ
local notation "Fcol" => chartHeatLocalDefectColumnTotal (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ
local notation "Bop" => chartCutoffL2Multiplier β ψ hβ hψ

local instance cutoffLocalColumnComparisonReal : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X

theorem exists_complexFibreCutoffLocalColumnComparison
    (hψsupport : tsupport ψ ⊆ tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j))
    (hglobal : ∀ y ∈ tsupport β, complexFibrePartitionTargetCutoff C σ hSmooth L P j y = 1)
    {d : ℝ} (hd : 0 < d) (hflat : ∀ y ∈ tsupport β, ∀ z ∈ ball y d, ψ z = 1) :
    ∃ T > 0, ∃ hTl : T ≤ τl, ∀ (t : ℝ) (ht : 0 < t) (htT : t ≤ T) (htg : t ≤ τg) (u : ChartL2),
      (∫ y : ℂ, u y • ((β y : ℂ) • Kcol t ht (htT.trans hTl) y)) =
        (Schur t ht htg).operator (U (Pi.single j (Bop u))) +
        U (Co (∫ y : ℂ, u y • (∫ s in Ioo 0 t, (β y : ℂ) • Heat (t-s) (R (Fcol s y))))) := by
  obtain ⟨T,hT,hTl,hfub⟩ :=
    exists_complexFibreReceivedLocalDefectHeatFubini C σ hSmooth L P A H j ψ hψ hd
  refine ⟨T,hT,hTl,?_⟩
  intro t ht htT htg u
  have htl : t ≤ τl := htT.trans hTl
  have hlocal : ∀ y ∈ tsupport β, ψ y = 1 := fun y hy => hflat y hy y (mem_ball_self hd)
  have hw : (Bop u : ℂ → ℂ) =ᵐ[volume] fun y => (β y : ℂ) * u y := by
    filter_upwards [chartCutoffL2Multiplier_ae_eq β ψ hβ hψ u] with y hy
    rw [hy]
    by_cases hyβ : y ∈ tsupport β
    · rw [hlocal y hyβ,Complex.ofReal_one,mul_one]
    · simp only [image_eq_zero_of_notMem_tsupport hyβ,Complex.ofReal_zero,zero_mul]
  have hws : ∀ᵐ y ∂volume, y ∉ tsupport β → Bop u y = 0 := by
    filter_upwards [hw] with y hy
    intro hyβ
    rw [hy,image_eq_zero_of_notMem_tsupport hyβ,Complex.ofReal_zero,zero_mul]
  have hcmp := complexFibreCutoffCorrectedOperator_eq_counted_add_defect C σ hSmooth L P A H
    j ψ hψ hψsupport (tsupport β) (Bop u) hws hlocal hglobal ht htl htg
  rw [complexFibreReceivedLocalCorrectedOperator_eq_integral_columns C σ hSmooth L P A H
    j ψ hψ ht htl (Bop u)] at hcmp
  have hleft : (∫ y : ℂ, Bop u y • Kcol t ht htl y) =
      ∫ y : ℂ, u y • ((β y : ℂ) • Kcol t ht htl y) := by
    apply integral_congr_ae
    filter_upwards [hw] with y hy
    rw [hy,smul_smul,mul_comm]
  have hfi := hfub (tsupport β) β.hasCompactSupport hflat (Bop u) hws t ht htT
  have hright : (∫ y : ℂ, Bop u y • (∫ s in Ioo 0 t, Heat (t-s) (R (Fcol s y)))) =
      ∫ y : ℂ, u y • (∫ s in Ioo 0 t, (β y : ℂ) • Heat (t-s) (R (Fcol s y))) := by
    apply integral_congr_ae
    filter_upwards [hw] with y hy
    rw [hy,integral_smul,smul_smul,mul_comm]
  rw [hleft,hfi.2,hright] at hcmp
  exact hcmp

end ArithCoh.Archimedean
