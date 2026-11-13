module

public import RequestProject.Archimedean.ComplexFibreGlobalAreaIntegral

/-! Genuine restriction of the original global area integral to any measurable
set. No measurability of an inverse chart outside its target is postulated. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped Topology
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)
local instance complexFibreGlobalAreaSetIntegralTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance complexFibreGlobalAreaSetIntegralMeasurable : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance complexFibreGlobalAreaSetIntegralBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (F : ComplexRationalPoint C σ → ℂ) (hF : Continuous F)
  (S : Set (ComplexRationalPoint C σ)) (hS : MeasurableSet S)

include hF hS

/-- The actual supported chart integrand remains integrable after a genuine
measurable-set cutoff on the original complex fibre. -/
theorem complexFibreSupportedAreaIndicator_integrable (i : P.frames) :
    Integrable (fun z : ℂ =>
      (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) *
        (A.weight i.val z : ℂ) *
        S.indicator F ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z)) := by
  let φ := complexFibreLineFrameChart C σ hSmooth L i.val
  have hi := (complexFibreChartAreaPushforward_integrable C σ hSmooth L P A i F hF).indicator hS
  have hp := (integrable_map_measure (hF.measurable.indicator hS).aestronglyMeasurable
    (complexFibreChartAreaInverse_aemeasurable C σ hSmooth L P A i)).mp hi
  change Integrable (fun z => S.indicator F (φ.symm z))
    ((volume.restrict φ.target).withDensity
      (fun z => ENNReal.ofReal (complexFibreSupportedAreaDensity C σ hSmooth L P A i z))) at hp
  have hw := (integrable_withDensity_iff_integrable_smul'
    (complexFibreSupportedAreaDensity_continuous C σ hSmooth L P A i).measurable.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mp hp
  simp_rw [ENNReal.toReal_ofReal
    (complexFibreSupportedAreaDensity_nonneg C σ hSmooth L P A i _)] at hw
  change IntegrableOn (fun z => complexFibreSupportedAreaDensity C σ hSmooth L P A i z •
    S.indicator F (φ.symm z)) φ.target at hw
  have hall := hw.integrable_of_forall_notMem_eq_zero (fun z hz => by
    rw [complexFibreSupportedAreaDensity_eq_zero C σ hSmooth L P A i hz, zero_smul])
  simpa only [complexFibreSupportedAreaDensity, Complex.real_smul, Complex.ofReal_mul] using hall

/-- The actual restricted global area integral is its literal supported chart
sum, including the same geometric set in every original inverse chart. -/
theorem complexFibreGlobalAreaMeasure_setIntegral :
    (∫ p in S, F p ∂complexFibreGlobalAreaMeasure C σ hSmooth L P A) =
      ∑ i : P.frames, ∫ z : ℂ,
        (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) *
          (A.weight i.val z : ℂ) *
          S.indicator F ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z) := by
  classical
  rw [← integral_indicator hS, complexFibreGlobalAreaMeasure,
    integral_finset_sum_measure (fun i _ =>
      (complexFibreChartAreaPushforward_integrable C σ hSmooth L P A i F hF).indicator hS)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_map (complexFibreChartAreaInverse_aemeasurable C σ hSmooth L P A i)
    (hF.measurable.indicator hS).aestronglyMeasurable]
  rw [complexFibreChartAreaMeasure, integral_withDensity_eq_integral_toReal_smul
    (complexFibreSupportedAreaDensity_continuous C σ hSmooth L P A i).measurable.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal
    (complexFibreSupportedAreaDensity_nonneg C σ hSmooth L P A i _)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
    rw [complexFibreSupportedAreaDensity_eq_zero C σ hSmooth L P A i hz, zero_smul])]
  simp only [complexFibreSupportedAreaDensity, Complex.real_smul, Complex.ofReal_mul]

end ArithCoh.Archimedean
