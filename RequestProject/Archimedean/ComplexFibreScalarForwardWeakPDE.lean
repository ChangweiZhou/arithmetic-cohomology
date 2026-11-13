module

public import RequestProject.Archimedean.ChartWeakDbarCompactHolomorphicMultiplier
public import RequestProject.Archimedean.ComplexFibreScalarDbarErrorRepresentative
public import RequestProject.Archimedean.ComplexFibreScalarFormCutoffComparison
public import RequestProject.Archimedean.ComplexFibreScalarClosedDbar
public import RequestProject.Archimedean.ComplexFibreAdjointMetricRecovery

/-!
# The actual scalar closed dbar domain implies the literal scalar weak PDE

Holomorphic unit division on the genuine partition compact cancels the
original line coefficient in the already proved closed-graph equation.
The scalar error is a bounded map with literal coefficient dbar(chi_i) f;
its construction uses the original completed error bound and introduces no
pointwise derivative-to-partition ratio estimate. The arbitrary original
area density and the actual graph and operator domains remain explicit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace MeasureTheory Set Filter
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance complexFibreScalarForwardWeakPDEPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance complexFibreScalarForwardWeakPDEPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance complexFibreScalarForwardWeakPDEPointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))

local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "F" => ComplexFibreScalarFormL2 C σ hSmooth P
local notation "V" => complexFibreScalarUnitFormL2Equiv C σ hSmooth P

/-- Reciprocal holomorphicity is derived from the actual unit's nonvanishing. -/
theorem complexFibreCanonicalUnitCoefficient_inv_analyticOnNhd (i : P.frames) :
    AnalyticOnNhd ℂ (fun z => (complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z)⁻¹)
      (complexFibreLineFrameTarget C σ hSmooth O i.val) :=
  (complexFibreCanonicalUnitCoefficient_analyticOnNhd C σ hSmooth i.val).inv
    (fun z hz => complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth i.val z hz)

/-- Actual bounded reciprocal-unit multiplication on the original compact. -/
def complexFibreInverseUnitChartMultiplier (i : P.frames) : ChartL2 →L[ℂ] ChartL2 :=
  chartL2CompactMultiplier
    (complexFibrePartitionChartCompact C σ hSmooth O P i)
    (complexFibrePartitionChartCompact_isCompact C σ hSmooth O P i)
    (fun z => (complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z)⁻¹)
    ((complexFibreCanonicalUnitCoefficient_inv_analyticOnNhd C σ hSmooth P i).continuousOn.mono
      (complexFibrePartitionChartCompact_subset C σ hSmooth O P i))

theorem complexFibreInverseUnitChartMultiplier_ae (i : P.frames) (q : ChartL2) :
    complexFibreInverseUnitChartMultiplier C σ hSmooth P i q =ᵐ[volume]
      fun z => (complexFibrePartitionChartCompact C σ hSmooth O P i).indicator
        (fun w => (complexFibreCanonicalUnitCoefficient C σ hSmooth i.val w)⁻¹) z * q z :=
  coeFn_chartL2CompactMultiplier _ _ _ _ q

/-- The reciprocal is exactly the already constructed conjugate-unit metric
coefficient, proved on the original target rather than postulated. -/
theorem complexFibreCanonicalUnitCoefficient_inv_eq_conjugate_metric
    (i : P.frames) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i.val).target) :
    (complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z)⁻¹ =
      star (complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z) *
        ((complexFibreCanonicalUnitMetric C σ hSmooth).weight i.val z : ℂ) := by
  symm
  simpa only [one_mul,
    mul_inv_cancel₀ (complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth i.val z hz),
    mul_one] using complexFibreCanonicalUnitMetric_conjugate_cancel C σ hSmooth P i z hz
      1 ((complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z)⁻¹)

/-- The original full form-coordinate comparison is inherited from the
accepted metric-cutoff identity and actual pointwise unit cancellation. -/
theorem complexFibreFormL2FiniteCoordinates_inverse_unit (i : P.frames) (form : F) :
    complexFibreInverseUnitChartMultiplier C σ hSmooth P i
      (complexFibreFormL2FiniteCoordinates C σ hSmooth O P H (V form) i) =
      complexFibreScalarFormL2PartitionCutoff C σ hSmooth P i form := by
  rw [complexFibreScalarFormL2PartitionCutoff_eq_conjugate_metric,
    complexFibreFormL2MetricCutoff_eq_multiplier]
  let q := complexFibreFormL2CoordinateProjection C σ hSmooth O P H i (V form)
  change complexFibreInverseUnitChartMultiplier C σ hSmooth P i q =
    complexFibreConjugateUnitChartMultiplier C σ hSmooth P i
      (chartL2CompactMultiplier
        (complexFibrePartitionChartCompact C σ hSmooth O P i)
        (complexFibrePartitionChartCompact_isCompact C σ hSmooth O P i)
        (fun z => ((complexFibreCanonicalUnitMetric C σ hSmooth).weight i.val z : ℂ))
        (complexFibreFormMetric_continuousOn_compact C σ hSmooth O P H i) q)
  apply Lp.ext
  filter_upwards [complexFibreInverseUnitChartMultiplier_ae C σ hSmooth P i q,
    coeFn_chartL2CompactMultiplier
      (complexFibrePartitionChartCompact C σ hSmooth O P i)
      (complexFibrePartitionChartCompact_isCompact C σ hSmooth O P i)
      (fun z => star (complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z))
      (complexFibreConjugateUnitCoefficient_continuousOn_partition C σ hSmooth P i)
      (chartL2CompactMultiplier
        (complexFibrePartitionChartCompact C σ hSmooth O P i)
        (complexFibrePartitionChartCompact_isCompact C σ hSmooth O P i)
        (fun z => ((complexFibreCanonicalUnitMetric C σ hSmooth).weight i.val z : ℂ))
        (complexFibreFormMetric_continuousOn_compact C σ hSmooth O P H i) q),
    coeFn_chartL2CompactMultiplier
      (complexFibrePartitionChartCompact C σ hSmooth O P i)
      (complexFibrePartitionChartCompact_isCompact C σ hSmooth O P i)
      (fun z => ((complexFibreCanonicalUnitMetric C σ hSmooth).weight i.val z : ℂ))
      (complexFibreFormMetric_continuousOn_compact C σ hSmooth O P H i) q]
    with z hi hc hm
  unfold complexFibreConjugateUnitChartMultiplier
  rw [hi, hc, hm]
  by_cases hz : z ∈ complexFibrePartitionChartCompact C σ hSmooth O P i
  · rw [indicator_of_mem hz, indicator_of_mem hz, indicator_of_mem hz,
      complexFibreCanonicalUnitCoefficient_inv_eq_conjugate_metric C σ hSmooth P i
        (complexFibrePartitionChartCompact_subset C σ hSmooth O P i hz)]
    exact mul_assoc _ _ _
  · simp only [indicator_of_notMem hz, zero_mul]

variable (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "E" => Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A)
local notation "U" => LinearIsometryEquiv.symm
  (complexFibreUnitLineScalarAreaL2Equiv C σ hSmooth P A)

/-- Division recovers the independently specified literal scalar cutoff. -/
theorem complexFibreLineL2FiniteCoordinates_inverse_unit (i : P.frames) (f : E) :
    complexFibreInverseUnitChartMultiplier C σ hSmooth P i
      (complexFibreLineL2FiniteCoordinates C σ hSmooth O P A H (U f) i) =
      complexFibreScalarAreaChartCutoff C σ hSmooth P A i f := by
  rw [complexFibreLineL2FiniteCoordinates_scalar]
  exact chartL2CompactMultiplier_inv_recover
    (complexFibrePartitionChartCompact C σ hSmooth O P i)
    (complexFibrePartitionChartCompact_isCompact C σ hSmooth O P i)
    (complexFibreCanonicalUnitCoefficient C σ hSmooth i.val)
    (complexFibreCanonicalUnitCoefficient_continuousOn_partition C σ hSmooth P i)
    (fun z hz => complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth i.val z
      (complexFibrePartitionChartCompact_subset C σ hSmooth O P i hz)) _
    (complexFibreScalarAreaChartCutoff_support C σ hSmooth P A i f)

/-- Support of the original completed error follows from its now literal
scalar representative and the actual derivative support. -/
theorem complexFibreLineL2DbarError_scalar_support (i : P.frames) (f : E) :
    ∀ᵐ z ∂volume, z ∉ complexFibrePartitionChartCompact C σ hSmooth O P i →
      complexFibreLineL2DbarError C σ hSmooth O P A H i (U f) z = 0 := by
  filter_upwards [complexFibreLineL2DbarError_scalar_ae C σ hSmooth P A i f]
    with z he hz
  have hd : chartDbar _ (complexFibrePartitionComplexWeightTest C σ hSmooth O P i) z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun ht => hz
      (complexFibreScalarPartitionDbarWeight_tsupport C σ hSmooth P i ht))
  rw [he, hd, zero_mul, zero_mul]

/-- A genuinely bounded scalar cutoff derivative on the full area-L2 space,
constructed from the original error bound and compact reciprocal multiplication. -/
def complexFibreScalarAreaDbarCutoffError (i : P.frames) : E →L[ℂ] ChartL2 :=
  (complexFibreInverseUnitChartMultiplier C σ hSmooth P i).comp
    ((complexFibreLineL2DbarError C σ hSmooth O P A H i).comp
      (U).toLinearIsometry.toContinuousLinearMap)

theorem complexFibreScalarAreaDbarCutoffError_apply (i : P.frames) (f : E) :
    complexFibreScalarAreaDbarCutoffError C σ hSmooth P A i f =
      complexFibreInverseUnitChartMultiplier C σ hSmooth P i
        (complexFibreLineL2DbarError C σ hSmooth O P A H i (U f)) := rfl

/-- The actual bounded map has coefficient dbar(chi_i) times the literal
inverse-chart representative of every global scalar a.e. class. -/
theorem complexFibreScalarAreaDbarCutoffError_ae (i : P.frames) (f : E) :
    complexFibreScalarAreaDbarCutoffError C σ hSmooth P A i f =ᵐ[volume]
      fun z => chartDbar _ (complexFibrePartitionComplexWeightTest C σ hSmooth O P i) z *
        f ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z) := by
  rw [complexFibreScalarAreaDbarCutoffError_apply]
  filter_upwards [complexFibreInverseUnitChartMultiplier_ae C σ hSmooth P i
      (complexFibreLineL2DbarError C σ hSmooth O P A H i (U f)),
    complexFibreLineL2DbarError_scalar_ae C σ hSmooth P A i f] with z hm he
  rw [hm, he]
  by_cases hz : z ∈ complexFibrePartitionChartCompact C σ hSmooth O P i
  · rw [indicator_of_mem hz]
    calc
      _ = ((complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z)⁻¹ *
          complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z) *
          (chartDbar _ (complexFibrePartitionComplexWeightTest C σ hSmooth O P i) z *
            f ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z)) := by ring
      _ = _ := by
        rw [inv_mul_cancel₀ (complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth i.val z
          (complexFibrePartitionChartCompact_subset C σ hSmooth O P i hz)), one_mul]
  · have hd : chartDbar _ (complexFibrePartitionComplexWeightTest C σ hSmooth O P i) z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => hz
        (complexFibreScalarPartitionDbarWeight_tsupport C σ hSmooth P i ht))
    simp only [indicator_of_notMem hz, hd, zero_mul]

theorem complexFibreScalarAreaDbarCutoffError_support (i : P.frames) (f : E) :
    ∀ᵐ z ∂volume, z ∉ complexFibrePartitionChartCompact C σ hSmooth O P i →
      complexFibreScalarAreaDbarCutoffError C σ hSmooth P A i f z = 0 :=
  chartL2CompactMultiplier_supported
    (complexFibrePartitionChartCompact C σ hSmooth O P i)
    (complexFibrePartitionChartCompact_isCompact C σ hSmooth O P i)
    (fun z => (complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z)⁻¹)
    ((complexFibreCanonicalUnitCoefficient_inv_analyticOnNhd C σ hSmooth P i).continuousOn.mono
      (complexFibrePartitionChartCompact_subset C σ hSmooth O P i))
    (complexFibreLineL2DbarError C σ hSmooth O P A H i (U f))

/-- Every actual scalar closed-graph pair satisfies
    dbar(chi_i f) = chi_i alpha_i + dbar(chi_i) f
in the original plane-L2 weak sense, with literal bounded cutoff coordinates. -/
theorem complexFibreScalarDbarGraph_hasWeakDbar (i : P.frames) (f : E) (form : F)
    (hgraph : (f, form) ∈ (complexFibreScalarClosedDbar C σ hSmooth P A).graph) :
    ChartHasWeakDbar
      (complexFibreScalarAreaChartCutoff C σ hSmooth P A i f)
      (complexFibreScalarFormL2PartitionCutoff C σ hSmooth P i form +
        complexFibreScalarAreaDbarCutoffError C σ hSmooth P A i f) := by
  have hunit := (complexFibreScalarClosedDbar_graph_unit_iff C σ hSmooth P A f form).mp hgraph
  rw [complexFibreIntegratedDbarOperator_graph] at hunit
  let g : complexFibreIntegratedGlobalGraph C σ hSmooth O P A H :=
    ⟨WithLp.toLp 2 (U f, V form), hunit⟩
  let u : ChartL2 := complexFibreLineL2FiniteCoordinates C σ hSmooth O P A H (U f) i
  let v : ChartL2 := complexFibreFormL2FiniteCoordinates C σ hSmooth O P H (V form) i
  let e : ChartL2 := complexFibreLineL2DbarError C σ hSmooth O P A H i (U f)
  have hweak := complexFibreIntegratedGlobalGraph_hasWeakDbar C σ hSmooth O P A H i g
  change ChartHasWeakDbar u (v + e) at hweak
  have hu : ∀ᵐ z ∂volume, z ∉ complexFibrePartitionChartCompact C σ hSmooth O P i → u z = 0 := by
    dsimp only [u]
    rw [complexFibreLineL2FiniteCoordinates_scalar]
    exact chartL2CompactMultiplier_supported _ _ _ _ _
  have hv : ∀ᵐ z ∂volume, z ∉ complexFibrePartitionChartCompact C σ hSmooth O P i →
      (v + e) z = 0 := by
    filter_upwards [complexFibreFormL2CoordinateProjection_support C σ hSmooth O P H i (V form),
      complexFibreLineL2DbarError_scalar_support C σ hSmooth P A i f,
      Lp.coeFn_add v e] with z hv he hadd hz
    simp only [Pi.add_apply] at hadd
    have hv' : v z = 0 := hv hz
    have he' : e z = 0 := he hz
    rw [hadd, hv', he', add_zero]
  have hm := ChartHasWeakDbar.compact_holomorphic
    (Ω := complexFibreLineFrameTarget C σ hSmooth O i.val)
    (complexFibrePartitionChartCompact_isCompact C σ hSmooth O P i)
    (complexFibrePartitionChartCompact_subset C σ hSmooth O P i)
    (complexFibreCanonicalUnitCoefficient_inv_analyticOnNhd C σ hSmooth P i) hweak hu hv
  change ChartHasWeakDbar
    (complexFibreInverseUnitChartMultiplier C σ hSmooth P i u)
    (complexFibreInverseUnitChartMultiplier C σ hSmooth P i (v + e)) at hm
  rw [map_add] at hm
  dsimp only [u, v, e] at hm
  rw [complexFibreLineL2FiniteCoordinates_inverse_unit,
    complexFibreFormL2FiniteCoordinates_inverse_unit,
    ← complexFibreScalarAreaDbarCutoffError_apply] at hm
  exact hm

/-- The literal weak equation on the full actual scalar dbar domain. -/
theorem complexFibreScalarClosedDbar_hasWeakDbar (i : P.frames)
    (f : (complexFibreScalarClosedDbar C σ hSmooth P A).domain) :
    ChartHasWeakDbar
      (complexFibreScalarAreaChartCutoff C σ hSmooth P A i f.val)
      (complexFibreScalarFormL2PartitionCutoff C σ hSmooth P i
          (complexFibreScalarClosedDbar C σ hSmooth P A f) +
        complexFibreScalarAreaDbarCutoffError C σ hSmooth P A i f.val) :=
  complexFibreScalarDbarGraph_hasWeakDbar C σ hSmooth P A i f.val _
    ((complexFibreScalarClosedDbar C σ hSmooth P A).mem_graph f)

end ArithCoh.Archimedean
