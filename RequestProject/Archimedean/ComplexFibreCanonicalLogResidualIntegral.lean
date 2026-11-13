module

public import RequestProject.Archimedean.ComplexFibreCanonicalScalarChartIntegral
public import RequestProject.Archimedean.ComplexFibreCanonicalLogAreaResidual
public import RequestProject.Archimedean.ChartCutoffLogParametrix

/-! Exact global compatibility of the original smooth logarithmic residual.
Its original geometric area integral is -1, derived from the genuine cutoff
logarithm test identity and actual chart area change of variables. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set TopologicalSpace
open ArithCoh.Curves
open scoped Topology Distributions
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance canonicalLogResidualIntegralTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance canonicalLogResidualIntegralMeasurable : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance canonicalLogResidualIntegralBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

/-- The actual original smooth residual has exactly mass -1 for the given
positive smooth area. No compatibility or canonical-area premise is assumed. -/
theorem complexFibreCanonicalLogAreaResidual_integral
    (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (q : ComplexRationalPoint C σ) :
    (∫ p, (complexFibreCanonicalLogAreaResidual C σ hSmooth A q).val p
      ∂complexFibreGlobalAreaMeasure C σ hSmooth O P A) = -1 := by
  let j := complexFibreCanonicalUnitFrameChart C σ q
  let φ := complexFibreLineFrameChart C σ hSmooth O j
  let Ω := complexFibreLineFrameTarget C σ hSmooth O j
  have ha := complexFibreCanonicalLogPole_mem_target C σ hSmooth q
  calc
    _ = ∫ z, (A.weight j z : ℂ) * complexFibreCanonicalLogAreaResidualTest C σ hSmooth A q z :=
      complexFibreCanonicalScalarChartTest_integral C σ hSmooth P A q
        (complexFibreCanonicalLogAreaResidualTest C σ hSmooth A q)
    _ = ∫ z, (2 * (Real.pi : ℂ))⁻¹ * chartCutoffLogResidual Ω (φ q) ha z := by
      apply integral_congr_ae
      filter_upwards with z
      exact chartCutoffLogAreaResidualTest_density_mul Ω (φ q) ha
        (A.weight j) (A.smooth j) (A.positive j) z
    _ = -1 := chartCutoffLogResidual_normalized_integral Ω (φ q) ha
end ArithCoh.Archimedean
