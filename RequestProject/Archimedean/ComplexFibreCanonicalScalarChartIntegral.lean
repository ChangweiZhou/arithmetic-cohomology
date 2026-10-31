module

public import RequestProject.Archimedean.ComplexFibreCanonicalScalarChartTest
public import RequestProject.Archimedean.ComplexFibreGlobalAreaChartIntegral
public import RequestProject.Archimedean.ComplexFibreScalarAreaL2

/-! The original global area integral of a constructed compact scalar chart
extension is the literal unpartitioned area-weighted coordinate integral.
The area comparison is the proved original chart change of variables. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set TopologicalSpace
open ArithCoh.Curves
open scoped Topology Distributions
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance canonicalScalarChartIntegralTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance canonicalScalarChartIntegralMeasurable : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance canonicalScalarChartIntegralBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

/-- A smooth original scalar supported in one original chart has its exact
unpartitioned chart integral, with no measure-identification hypothesis. -/
theorem complexFibreSmoothScalar_supported_chart_integral
    (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
    (hf : tsupport f.val ⊆ (complexFibreLineFrameChart C σ hSmooth O j).source) :
    (∫ p, f.val p ∂complexFibreGlobalAreaMeasure C σ hSmooth O P A) =
      ∫ z in (complexFibreLineFrameChart C σ hSmooth O j).target,
        (A.weight j z : ℂ) * f.val ((complexFibreLineFrameChart C σ hSmooth O j).symm z) := by
  let φ := complexFibreLineFrameChart C σ hSmooth O j
  have hzero (p) (hp : p ∉ φ.source) : f.val p = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hs => hp (hf hs))
  calc
    _ = ∫ p in φ.source, f.val p ∂complexFibreGlobalAreaMeasure C σ hSmooth O P A :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ = ∫ z in φ.target, (A.weight j z : ℂ) * φ.source.indicator f.val (φ.symm z) :=
      complexFibreGlobalAreaMeasure_chart_setIntegral C σ hSmooth O P A f.val
        (complexFibreSmoothScalar_continuous C σ hSmooth f) j φ.source
        φ.open_source.measurableSet (Subset.rfl)
    _ = _ := by
      apply setIntegral_congr_fun φ.open_target.measurableSet
      intro z hz
      change (A.weight j z : ℂ) * φ.source.indicator f.val (φ.symm z) =
        (A.weight j z : ℂ) * f.val (φ.symm z)
      rw [Set.indicator_of_mem (φ.map_target hz)]

/-- The constructed original scalar extension integrates to its literal
area-weighted compact coordinate test on the entire complex plane. -/
theorem complexFibreCanonicalScalarChartTest_integral
    (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (q : ComplexRationalPoint C σ)
    (t : 𝓓(complexFibreLineFrameTarget C σ hSmooth O
      (complexFibreCanonicalUnitFrameChart C σ q), ℂ)) :
    (∫ p, (complexFibreCanonicalScalarChartTest C σ hSmooth q t).val p
      ∂complexFibreGlobalAreaMeasure C σ hSmooth O P A) =
      ∫ z, (A.weight (complexFibreCanonicalUnitFrameChart C σ q) z : ℂ) * t z := by
  let j := complexFibreCanonicalUnitFrameChart C σ q
  let φ := complexFibreLineFrameChart C σ hSmooth O j
  rw [complexFibreSmoothScalar_supported_chart_integral C σ hSmooth P A _ j
    (complexFibreCanonicalScalarChartTest_tsupport_subset_source C σ hSmooth q t)]
  calc
    _ = ∫ z in φ.target, (A.weight j z : ℂ) * t z := by
      apply setIntegral_congr_fun φ.open_target.measurableSet
      intro z hz
      change (A.weight j z : ℂ) *
        (complexFibreCanonicalScalarChartTest C σ hSmooth q t).val (φ.symm z) =
        (A.weight j z : ℂ) * t z
      rw [complexFibreCanonicalScalarChartTest_in_chart C σ hSmooth q t z hz]
    _ = _ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      have ht : t z = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hz (t.tsupport_subset hs))
      rw [ht, mul_zero]
end ArithCoh.Archimedean
