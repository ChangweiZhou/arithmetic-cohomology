module

public import RequestProject.Archimedean.ComplexFibreBorelChartExtension
public import RequestProject.Archimedean.ChartCutoffLogResidual
public import RequestProject.Archimedean.ComplexFibreScalarUnitCore

/-!
# An actual globally integrable cutoff negative logarithm

For a prescribed original point p, choose the existing canonical unit frame
chart centered at p and extend its actual compact cutoff negative logarithm
by zero outside that chart. The potential is Borel and integrable for the
original geometric area. No continuity at the pole is asserted or used.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped Topology ContDiff Distributions

namespace ArithCoh.Archimedean

/-- The totalized logarithm is Borel, including at its pole. -/
theorem chartCutoffNegLogPotential_measurable
    (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω) :
    Measurable (chartCutoffNegLogPotential Ω a ha) := by
  have hl : Measurable (chartLogNormAt a) :=
    chartLogNorm_measurable.comp (measurable_id.sub measurable_const)
  exact ((chartLogCutoff Ω a ha).contDiff.continuous.measurable.mul hl).neg

/-- The compact cutoff support controls the singular potential, regardless
of the totalized logarithm's value at its pole. -/
theorem chartCutoffNegLogPotential_eq_zero_off_cutoff
    (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω) {z : ℂ}
    (hz : z ∉ tsupport (chartLogCutoff Ω a ha)) :
    chartCutoffNegLogPotential Ω a ha z = 0 := by
  rw [chartCutoffNegLogPotential, image_eq_zero_of_notMem_tsupport hz, zero_mul, neg_zero]

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance globalCutoffNegLogPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance globalCutoffNegLogPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance globalCutoffNegLogPointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

/-- The actual original chart target used for the cutoff potential. -/
def complexFibreCutoffLogChartTarget (p : ComplexRationalPoint C σ) : Opens ℂ :=
  ⟨(complexFibreLineFrameChart C σ hSmooth O (complexFibreCanonicalUnitFrameChart C σ p)).target,
    (complexFibreLineFrameChart C σ hSmooth O (complexFibreCanonicalUnitFrameChart C σ p)).open_target⟩

/-- The local pole is the coordinate of the prescribed original point. -/
def complexFibreCutoffLogChartPole (p : ComplexRationalPoint C σ) : ℂ :=
  complexFibreLineFrameChart C σ hSmooth O (complexFibreCanonicalUnitFrameChart C σ p) p

theorem complexFibreCutoffLogChartPole_mem (p : ComplexRationalPoint C σ) :
    complexFibreCutoffLogChartPole C σ hSmooth p ∈ complexFibreCutoffLogChartTarget C σ hSmooth p :=
  (complexFibreLineFrameChart C σ hSmooth O (complexFibreCanonicalUnitFrameChart C σ p)).map_source
    (complexFibreLineFrameChart_mem_source C σ hSmooth O (complexFibreCanonicalUnitFrameChart C σ p))

/-- A literal singular potential on original geometric points, zero outside
the canonical unit chart chosen at the prescribed point. -/
def complexFibreGlobalCutoffNegLog (p : ComplexRationalPoint C σ) :
    ComplexRationalPoint C σ → ℂ :=
  complexFibreBorelChartExtension C σ hSmooth O (complexFibreCanonicalUnitFrameChart C σ p)
    (chartCutoffNegLogPotential (complexFibreCutoffLogChartTarget C σ hSmooth p)
      (complexFibreCutoffLogChartPole C σ hSmooth p)
      (complexFibreCutoffLogChartPole_mem C σ hSmooth p))

/-- Exact original-chart formula, not an a.e. choice of representative. -/
theorem complexFibreGlobalCutoffNegLog_apply
    (p q : ComplexRationalPoint C σ)
    (hq : q ∈ (complexFibreLineFrameChart C σ hSmooth O
      (complexFibreCanonicalUnitFrameChart C σ p)).source) :
    complexFibreGlobalCutoffNegLog C σ hSmooth p q =
      chartCutoffNegLogPotential (complexFibreCutoffLogChartTarget C σ hSmooth p)
        (complexFibreCutoffLogChartPole C σ hSmooth p)
        (complexFibreCutoffLogChartPole_mem C σ hSmooth p)
        (complexFibreLineFrameChart C σ hSmooth O (complexFibreCanonicalUnitFrameChart C σ p) q) :=
  complexFibreBorelChartExtension_apply C σ hSmooth O _ _ hq

theorem complexFibreGlobalCutoffNegLog_eq_zero
    (p q : ComplexRationalPoint C σ)
    (hq : q ∉ (complexFibreLineFrameChart C σ hSmooth O
      (complexFibreCanonicalUnitFrameChart C σ p)).source) :
    complexFibreGlobalCutoffNegLog C σ hSmooth p q = 0 :=
  complexFibreBorelChartExtension_eq_zero C σ hSmooth O _ _ hq

theorem complexFibreGlobalCutoffNegLog_measurable (p : ComplexRationalPoint C σ) :
    Measurable (complexFibreGlobalCutoffNegLog C σ hSmooth p) :=
  complexFibreBorelChartExtension_measurable C σ hSmooth O _ _
    (chartCutoffNegLogPotential_measurable _ _ _)

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))

/-- Integrability against the actual original finite chart-sum area measure.
The singularity is handled by local logarithmic L1 and exact overlap Jacobians;
no continuity or supplied integrability of the global potential is required. -/
theorem complexFibreGlobalCutoffNegLog_integrable (p : ComplexRationalPoint C σ) :
    Integrable (complexFibreGlobalCutoffNegLog C σ hSmooth p)
      (complexFibreGlobalAreaMeasure C σ hSmooth O P A) := by
  let Ω := complexFibreCutoffLogChartTarget C σ hSmooth p
  let a := complexFibreCutoffLogChartPole C σ hSmooth p
  let ha : a ∈ Ω := complexFibreCutoffLogChartPole_mem C σ hSmooth p
  exact complexFibreBorelChartExtension_integrable C σ hSmooth O P A
    (complexFibreCanonicalUnitFrameChart C σ p) (chartCutoffNegLogPotential Ω a ha)
    (chartCutoffNegLogPotential_measurable Ω a ha)
    (chartCutoffNegLogPotential_integrable Ω a ha)
    (tsupport (chartLogCutoff Ω a ha)) (chartLogCutoff Ω a ha).hasCompactSupport
    (chartLogCutoff Ω a ha).tsupport_subset
    (fun z hz => chartCutoffNegLogPotential_eq_zero_off_cutoff Ω a ha hz)

end ArithCoh.Archimedean
