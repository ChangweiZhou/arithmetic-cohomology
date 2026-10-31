module

public import RequestProject.Archimedean.ComplexFibreGlobalAreaChartIntegral

/-! Actual compact coordinate subsets, in particular closed coordinate disks,
are attached to the genuine global area integral without a supplied measure
comparison. Their inverse-chart images are proved Borel by compactness. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped Topology
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)
local instance compactChartAreaTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance compactChartAreaMeasurable : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance compactChartAreaBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

theorem complexFibreGlobalAreaMeasure_compact_chart_integral
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (F : ComplexRationalPoint C σ → ℂ) (hF : Continuous F)
    (j : ComplexFibreLineFrameChartIndex C σ L)
    (B : Set ℂ) (hB : IsCompact B)
    (hBj : B ⊆ (complexFibreLineFrameChart C σ hSmooth L j).target) :
    (∫ p in (complexFibreLineFrameChart C σ hSmooth L j).symm '' B,
      F p ∂complexFibreGlobalAreaMeasure C σ hSmooth L P A) =
      ∫ z in B, (A.weight j z : ℂ) *
        F ((complexFibreLineFrameChart C σ hSmooth L j).symm z) := by
  classical
  letI := complexRationalPoint_t2Space C σ
  let φ := complexFibreLineFrameChart C σ hSmooth L j
  let S := φ.symm '' B
  have hS : MeasurableSet S :=
    (hB.image_of_continuousOn (φ.symm.continuousOn.mono hBj)).isClosed.measurableSet
  have hSj : S ⊆ φ.source := by
    rintro p ⟨z, hz, rfl⟩
    exact φ.map_target (hBj hz)
  have hmem (z : ℂ) (hz : z ∈ φ.target) : φ.symm z ∈ S ↔ z ∈ B := by
    constructor
    · rintro ⟨w, hw, heq⟩
      have he := congrArg φ heq
      rw [φ.right_inv (hBj hw), φ.right_inv hz] at he
      exact he ▸ hw
    · intro hzB
      exact ⟨z, hzB, rfl⟩
  calc
    _ = ∫ z in φ.target, (A.weight j z : ℂ) * S.indicator F (φ.symm z) :=
      complexFibreGlobalAreaMeasure_chart_setIntegral C σ hSmooth L P A F hF j S hS hSj
    _ = ∫ z in φ.target,
        B.indicator (fun w => (A.weight j w : ℂ) * F (φ.symm w)) z := by
      apply setIntegral_congr_fun φ.open_target.measurableSet
      intro z hz
      by_cases hzB : z ∈ B
      · simp only [Set.indicator_of_mem hzB, Set.indicator_of_mem ((hmem z hz).mpr hzB)]
      · simp only [Set.indicator_of_notMem hzB,
          Set.indicator_of_notMem (mt (hmem z hz).mp hzB), mul_zero]
    _ = ∫ z in B, (A.weight j z : ℂ) * F (φ.symm z) := by
      rw [setIntegral_indicator hB.isClosed.measurableSet, inter_eq_right.mpr hBj]

/-- The actual area integral on any closed disk contained in the original
chart target is precisely the unpartitioned coordinate disk integral. -/
theorem complexFibreGlobalAreaMeasure_closedDisk_integral
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (F : ComplexRationalPoint C σ → ℂ) (hF : Continuous F)
    (j : ComplexFibreLineFrameChartIndex C σ L) (c : ℂ) (r : ℝ)
    (hBj : Metric.closedBall c r ⊆ (complexFibreLineFrameChart C σ hSmooth L j).target) :
    (∫ p in (complexFibreLineFrameChart C σ hSmooth L j).symm '' Metric.closedBall c r,
      F p ∂complexFibreGlobalAreaMeasure C σ hSmooth L P A) =
      ∫ z in Metric.closedBall c r, (A.weight j z : ℂ) *
        F ((complexFibreLineFrameChart C σ hSmooth L j).symm z) :=
  complexFibreGlobalAreaMeasure_compact_chart_integral C σ hSmooth L P A F hF j _
    (isCompact_closedBall c r) hBj

end ArithCoh.Archimedean
