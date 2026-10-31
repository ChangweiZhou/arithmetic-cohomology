module

public import RequestProject.Archimedean.ComplexFibreGlobalAreaSetIntegral
public import RequestProject.Archimedean.ComplexFibreSupportedDensityPartition

/-! A genuine global area integral over a measurable set contained in one
original chart equals the unpartitioned integral in that chart. The proof uses
actual coordinate Jacobians and the original partition of unity. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped Topology
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)
local instance complexFibreGlobalAreaChartIntegralTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance complexFibreGlobalAreaChartIntegralMeasurable : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance complexFibreGlobalAreaChartIntegralBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

/-- Exact single-chart localization of the actual global area integral. -/
theorem complexFibreGlobalAreaMeasure_chart_setIntegral
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (F : ComplexRationalPoint C σ → ℂ) (hF : Continuous F)
    (j : ComplexFibreLineFrameChartIndex C σ L)
    (S : Set (ComplexRationalPoint C σ)) (hS : MeasurableSet S)
    (hSj : S ⊆ (complexFibreLineFrameChart C σ hSmooth L j).source) :
    (∫ p in S, F p ∂complexFibreGlobalAreaMeasure C σ hSmooth L P A) =
      ∫ z in (complexFibreLineFrameChart C σ hSmooth L j).target,
        (A.weight j z : ℂ) *
          S.indicator F ((complexFibreLineFrameChart C σ hSmooth L j).symm z) := by
  classical
  let φ := complexFibreLineFrameChart C σ hSmooth L
  let ρ : ComplexFibreLineFrameChartIndex C σ L → ℂ → ℂ := fun i =>
    (φ i).target.indicator (fun z => (A.weight i z : ℂ) * S.indicator F ((φ i).symm z))
  have hzero (i) (z : ℂ) (hz : z ∉ (φ i).target) : ρ i z = 0 :=
    Set.indicator_of_notMem hz _
  have hentry (i : P.frames) (z : ℂ) :
      (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) *
          (A.weight i.val z : ℂ) * S.indicator F ((φ i.val).symm z) =
        (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) * ρ i.val z := by
    by_cases hz : z ∈ (φ i.val).target
    · simp only [ρ, Set.indicator_of_mem hz]
      ring
    · rw [hzero i.val z hz, complexFibrePartitionChartWeight, if_neg hz,
        Complex.ofReal_zero, zero_mul, zero_mul, zero_mul]
  have hcollapse := complexFibreSupportedDensity_partition_integral C σ hSmooth L P j ρ
    hzero
    (by
      intro i z hz hj
      change z ∈ (φ i).target at hz
      have hs : (φ i).symm z ∉ S := fun h => hj (hSj h)
      simp only [ρ, Set.indicator_of_mem hz, Set.indicator_of_notMem hs, mul_zero])
    (by
      intro i z hz
      change z ∈ ((φ i).symm.trans (φ j)).source at hz
      change ρ i z = (Complex.normSq (deriv ((φ i).symm.trans (φ j)) z) : ℂ) *
        ρ j (((φ i).symm.trans (φ j)) z)
      have hi : z ∈ (φ i).target := hz.1
      have hj : ((φ i).symm.trans (φ j)) z ∈ (φ j).target := (φ j).map_source hz.2
      have hinv : (φ j).symm (((φ i).symm.trans (φ j)) z) = (φ i).symm z :=
        (φ j).left_inv hz.2
      simp only [ρ, Set.indicator_of_mem hi, Set.indicator_of_mem hj]
      rw [A.transition i j z hz, Complex.ofReal_mul, hinv]
      ring)
    (by
      intro i
      exact (complexFibreSupportedAreaIndicator_integrable C σ hSmooth L P A F hF S hS i).congr
        (Eventually.of_forall (hentry i)))
  calc
    _ = ∑ i : P.frames, ∫ z : ℂ,
        (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) *
          (A.weight i.val z : ℂ) * S.indicator F ((φ i.val).symm z) :=
      complexFibreGlobalAreaMeasure_setIntegral C σ hSmooth L P A F hF S hS
    _ = ∑ i : P.frames, ∫ z : ℂ,
        (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) * ρ i.val z := by
      apply Finset.sum_congr rfl
      intro i _
      exact integral_congr_ae (Eventually.of_forall (hentry i))
    _ = ∫ z : ℂ, ρ j z := hcollapse
    _ = _ := integral_indicator (φ j).open_target.measurableSet

end ArithCoh.Archimedean
