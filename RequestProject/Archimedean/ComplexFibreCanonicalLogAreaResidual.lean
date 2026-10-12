module

public import RequestProject.Archimedean.ChartCutoffLogAreaResidual
public import RequestProject.Archimedean.ComplexFibreCanonicalScalarChartTest
public import RequestProject.Archimedean.ComplexFibreSmoothAreaDensity

/-!
# Original global attachment of the normalized logarithmic residual

In the actual canonical unit frame at the pole, the genuine compact test
R/(2 pi A) is extended into the unchanged original smooth scalar carrier.
The exact chart value and support away from the original pole are proved.
No global area integral formula or canonical-measure identification is supplied.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Set Filter TopologicalSpace
open ArithCoh.Curves
open scoped Topology ContDiff Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance canonicalLogAreaResidualPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance canonicalLogAreaResidualPointT2 :
    T2Space (ComplexRationalPoint C σ) := complexRationalPoint_t2Space C σ

variable (A : ComplexFibreSmoothAreaDensity C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf)) (q : ComplexRationalPoint C σ)

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "i" => complexFibreCanonicalUnitFrameChart C σ q
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O i
local notation "Ω" => complexFibreLineFrameTarget C σ hSmooth O i

/-- The actual original pole has its coordinate in the actual frame-chart target. -/
theorem complexFibreCanonicalLogPole_mem_target : (φ) q ∈ Ω :=
  (φ).map_source (complexFibreLineFrameChart_mem_source C σ hSmooth O i)

/-- The actual chart residual divided by the given positive area density. -/
def complexFibreCanonicalLogAreaResidualTest : 𝓓(Ω, ℂ) :=
  chartCutoffLogAreaResidualTest Ω ((φ) q)
    (complexFibreCanonicalLogPole_mem_target C σ hSmooth q)
    (A.weight i) (A.smooth i) (A.positive i)

/-- The normalized residual is an original global smooth scalar, not a new carrier. -/
def complexFibreCanonicalLogAreaResidual : complexFibreSmoothScalarSubmodule C σ hSmooth :=
  complexFibreCanonicalScalarChartTest C σ hSmooth q
    (complexFibreCanonicalLogAreaResidualTest C σ hSmooth A q)

/-- Exact inverse-chart values, with the literal constructed residual and area weight. -/
theorem complexFibreCanonicalLogAreaResidual_in_chart (z : ℂ) (hz : z ∈ (φ).target) :
    (complexFibreCanonicalLogAreaResidual C σ hSmooth A q).val ((φ).symm z) =
      ((2 * (Real.pi : ℂ))⁻¹ * (A.weight i z : ℂ)⁻¹) *
        chartCutoffLogResidual Ω ((φ) q)
          (complexFibreCanonicalLogPole_mem_target C σ hSmooth q) z := by
  calc
    _ = complexFibreCanonicalLogAreaResidualTest C σ hSmooth A q z :=
      complexFibreCanonicalScalarChartTest_in_chart C σ hSmooth q
        (complexFibreCanonicalLogAreaResidualTest C σ hSmooth A q) z hz
    _ = _ := rfl

/-- The chart density cancels pointwise in the literal original scalar coefficient. -/
theorem complexFibreCanonicalLogAreaResidual_density_mul (z : ℂ) (hz : z ∈ (φ).target) :
    (A.weight i z : ℂ) *
        (complexFibreCanonicalLogAreaResidual C σ hSmooth A q).val ((φ).symm z) =
      (2 * (Real.pi : ℂ))⁻¹ * chartCutoffLogResidual Ω ((φ) q)
        (complexFibreCanonicalLogPole_mem_target C σ hSmooth q) z := by
  rw [complexFibreCanonicalLogAreaResidual_in_chart C σ hSmooth A q z hz]
  exact chartCutoffLogAreaResidualTest_density_mul Ω ((φ) q)
    (complexFibreCanonicalLogPole_mem_target C σ hSmooth q)
    (A.weight i) (A.smooth i) (A.positive i) z

/-- Support remains in the actual inverse-chart compact set of the residual test. -/
theorem complexFibreCanonicalLogAreaResidual_tsupport_subset :
    tsupport (complexFibreCanonicalLogAreaResidual C σ hSmooth A q).val ⊆
      complexFibreGlobalChartTestCompact C σ hSmooth O i
        (complexFibreCanonicalLogAreaResidualTest C σ hSmooth A q) :=
  complexFibreCanonicalScalarChartTest_tsupport_subset C σ hSmooth q
    (complexFibreCanonicalLogAreaResidualTest C σ hSmooth A q)

/-- The original global residual is supported inside the selected original chart. -/
theorem complexFibreCanonicalLogAreaResidual_tsupport_subset_source :
    tsupport (complexFibreCanonicalLogAreaResidual C σ hSmooth A q).val ⊆ (φ).source :=
  complexFibreCanonicalScalarChartTest_tsupport_subset_source C σ hSmooth q
    (complexFibreCanonicalLogAreaResidualTest C σ hSmooth A q)

/-- The actual physical compact support excludes the original pole. -/
theorem complexFibreCanonicalLogAreaResidual_notMem_compact_pole :
    q ∉ complexFibreGlobalChartTestCompact C σ hSmooth O i
      (complexFibreCanonicalLogAreaResidualTest C σ hSmooth A q) := by
  let t := complexFibreCanonicalLogAreaResidualTest C σ hSmooth A q
  have ha : (φ) q ∉ tsupport t :=
    chartCutoffLogAreaResidualTest_notMem_tsupport_pole Ω ((φ) q)
      (complexFibreCanonicalLogPole_mem_target C σ hSmooth q)
      (A.weight i) (A.smooth i) (A.positive i)
  rintro ⟨z, hz, heq⟩
  have he : (φ) q = z :=
    (congrArg (φ) heq.symm).trans ((φ).right_inv (t.tsupport_subset hz))
  exact ha (he.symm ▸ hz)

/-- Hence the original smooth residual vanishes on a neighborhood of the pole. -/
theorem complexFibreCanonicalLogAreaResidual_notMem_tsupport_pole :
    q ∉ tsupport (complexFibreCanonicalLogAreaResidual C σ hSmooth A q).val :=
  fun h => complexFibreCanonicalLogAreaResidual_notMem_compact_pole C σ hSmooth A q
    (complexFibreCanonicalLogAreaResidual_tsupport_subset C σ hSmooth A q h)

theorem complexFibreCanonicalLogAreaResidual_eventuallyEq_zero :
    (complexFibreCanonicalLogAreaResidual C σ hSmooth A q).val =ᶠ[𝓝 q] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp
    (complexFibreCanonicalLogAreaResidual_notMem_tsupport_pole C σ hSmooth A q)

end ArithCoh.Archimedean
