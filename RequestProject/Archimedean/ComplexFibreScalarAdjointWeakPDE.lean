module

public import RequestProject.Archimedean.ChartWeakDpartialCompactHolomorphicMultiplier
public import RequestProject.Archimedean.ComplexFibreScalarFormCutoffComparison
public import RequestProject.Archimedean.ComplexFibreScalarAreaLocalizationComparison
public import RequestProject.Archimedean.ComplexFibreScalarAdjointComparison
public import RequestProject.Archimedean.ComplexFibreIntegratedAdjointLocalization

/-!
# The actual scalar Hilbert adjoint implies the literal scalar weak chart PDE

Every actual scalar adjoint graph pair satisfies the original partition-cutoff
weak partial equation, with the form and scalar coordinates already identified
by their literal smooth and a.e. representatives. Multiplication by the actual
conjugate holomorphic unit cancels the original Hermitian weight. The area
factor is the original arbitrary A, acting as a bounded compact multiplier on
ordinary plane L2. No smooth adjoint-domain converse or canonical Faltings
probability normalization is asserted.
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
local instance complexFibreScalarAdjointWeakPDEPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance complexFibreScalarAdjointWeakPDEPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance complexFibreScalarAdjointWeakPDEPointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "E" => Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A)
local notation "F" => ComplexFibreScalarFormL2 C σ hSmooth P
local notation "U" => LinearIsometryEquiv.symm
  (complexFibreUnitLineScalarAreaL2Equiv C σ hSmooth P A)
local notation "V" => complexFibreScalarUnitFormL2Equiv C σ hSmooth P

theorem complexFibreScalarAreaCutoffWeight_continuousOn (i : P.frames) :
    ContinuousOn (fun z => (A.weight i.val z : ℂ))
      (complexFibrePartitionChartCompact C σ hSmooth O P i) :=
  Complex.continuous_ofReal.comp_continuousOn
    ((A.smooth i.val).continuousOn.mono
      (complexFibrePartitionChartCompact_subset C σ hSmooth O P i))

/-- Actual area multiplication on the original compact carrier, composed
with the independently constructed ordinary-L2 scalar cutoff. -/
def complexFibreScalarAreaWeightedChartCutoff (i : P.frames) : E →L[ℂ] ChartL2 :=
  (chartL2CompactMultiplier
    (complexFibrePartitionChartCompact C σ hSmooth O P i)
    (complexFibrePartitionChartCompact_isCompact C σ hSmooth O P i)
    (fun z => (A.weight i.val z : ℂ))
    (complexFibreScalarAreaCutoffWeight_continuousOn C σ hSmooth P A i)).comp
      (complexFibreScalarAreaChartCutoff C σ hSmooth P A i)

/-- The right-hand side is literally A_i chi_i f after the actual inverse chart. -/
theorem complexFibreScalarAreaWeightedChartCutoff_ae (i : P.frames) (f : E) :
    complexFibreScalarAreaWeightedChartCutoff C σ hSmooth P A i f =ᵐ[volume]
      fun z => (A.weight i.val z : ℂ) *
        (complexFibrePartitionChartWeight C σ hSmooth O P i z : ℂ) *
          f ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z) := by
  filter_upwards [coeFn_chartL2CompactMultiplier
      (complexFibrePartitionChartCompact C σ hSmooth O P i)
      (complexFibrePartitionChartCompact_isCompact C σ hSmooth O P i)
      (fun z => (A.weight i.val z : ℂ))
      (complexFibreScalarAreaCutoffWeight_continuousOn C σ hSmooth P A i)
      (complexFibreScalarAreaChartCutoff C σ hSmooth P A i f),
    complexFibreScalarAreaChartCutoff_ae C σ hSmooth P A i f] with z hm hf
  change chartL2CompactMultiplier
    (complexFibrePartitionChartCompact C σ hSmooth O P i)
    (complexFibrePartitionChartCompact_isCompact C σ hSmooth O P i)
    (fun z => (A.weight i.val z : ℂ))
    (complexFibreScalarAreaCutoffWeight_continuousOn C σ hSmooth P A i)
    (complexFibreScalarAreaChartCutoff C σ hSmooth P A i f) z = _
  rw [hm, hf]
  by_cases hz : z ∈ complexFibrePartitionChartCompact C σ hSmooth O P i
  · rw [indicator_of_mem hz]
    ring
  · have hzero : complexFibrePartitionChartWeight C σ hSmooth O P i z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => hz
        (complexFibrePartitionChartWeight_tsupport C σ hSmooth O P i ht))
    simp only [indicator_of_notMem hz, hzero, Complex.ofReal_zero, zero_mul, mul_zero]

theorem complexFibreScalarAreaWeightedChartCutoff_support (i : P.frames) (f : E) :
    ∀ᵐ z ∂volume, z ∉ complexFibrePartitionChartCompact C σ hSmooth O P i →
      complexFibreScalarAreaWeightedChartCutoff C σ hSmooth P A i f z = 0 :=
  chartL2CompactMultiplier_supported
    (complexFibrePartitionChartCompact C σ hSmooth O P i)
    (complexFibrePartitionChartCompact_isCompact C σ hSmooth O P i)
    (fun z => (A.weight i.val z : ℂ))
    (complexFibreScalarAreaCutoffWeight_continuousOn C σ hSmooth P A i)
    (complexFibreScalarAreaChartCutoff C σ hSmooth P A i f)

/-- Exact cancellation on every actual scalar a.e. class, not only smooth inputs. -/
theorem complexFibreAdjointScalarCutoff_conjugate_unit (i : P.frames) (f : E) :
    complexFibreConjugateUnitChartMultiplier C σ hSmooth P i
        (complexFibreAdjointScalarCutoff C σ hSmooth O P A H i (U f)) =
      complexFibreScalarAreaWeightedChartCutoff C σ hSmooth P A i f := by
  apply Lp.ext
  filter_upwards [coeFn_chartL2CompactMultiplier
      (complexFibrePartitionChartCompact C σ hSmooth O P i)
      (complexFibrePartitionChartCompact_isCompact C σ hSmooth O P i)
      (fun z => star (complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z))
      (complexFibreConjugateUnitCoefficient_continuousOn_partition C σ hSmooth P i)
      (complexFibreAdjointScalarCutoff C σ hSmooth O P A H i (U f)),
    complexFibreAdjointScalarCutoff_scalar_ae C σ hSmooth P A i f,
    complexFibreScalarAreaWeightedChartCutoff_ae C σ hSmooth P A i f] with z hm hs ha
  unfold complexFibreConjugateUnitChartMultiplier
  rw [hm, hs, ha]
  by_cases hz : z ∈ complexFibrePartitionChartCompact C σ hSmooth O P i
  · rw [indicator_of_mem hz, Complex.ofReal_mul]
    calc
      _ = star (complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z) *
          ((((A.weight i.val z : ℂ) *
              (complexFibrePartitionChartWeight C σ hSmooth O P i z : ℂ)) *
              ((complexFibreCanonicalUnitMetric C σ hSmooth).weight i.val z : ℂ)) *
            (complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z *
              f ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z))) := by ring
      _ = _ := complexFibreCanonicalUnitMetric_conjugate_cancel C σ hSmooth P i z
        (complexFibrePartitionChartCompact_subset C σ hSmooth O P i hz) _ _
  · have hzero : complexFibrePartitionChartWeight C σ hSmooth O P i z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => hz
        (complexFibrePartitionChartWeight_tsupport C σ hSmooth O P i ht))
    simp only [indicator_of_notMem hz, hzero, Complex.ofReal_zero, zero_mul, mul_zero]

/-- Every genuine scalar adjoint graph pair satisfies the scalar weak PDE
partial(chi_i alpha_i) = (partial chi_i) alpha_i - A_i chi_i f.
All three coordinates are the already constructed actual bounded cutoffs. -/
theorem complexFibreScalarAdjointGraph_hasWeakDpartial (i : P.frames)
    (form : F) (f : E)
    (hgraph : (form, f) ∈ (complexFibreScalarDbarAdjoint C σ hSmooth P A).graph) :
    ChartHasWeakDpartial
      (complexFibreScalarFormL2PartitionCutoff C σ hSmooth P i form)
      (complexFibreScalarFormL2PartitionDpartialCutoff C σ hSmooth P i form -
        complexFibreScalarAreaWeightedChartCutoff C σ hSmooth P A i f) := by
  have hunit := (complexFibreScalarDbarAdjoint_graph_unit_iff C σ hSmooth P A form f).mp hgraph
  let g : complexFibreIntegratedAdjointGraph C σ hSmooth O P A H :=
    ⟨WithLp.toLp 2 (V form, U f), hunit⟩
  let u : ChartL2 := complexFibreFormL2MetricCutoff C σ hSmooth O P H i (V form)
  let e : ChartL2 := complexFibreFormL2AdjointCutoffError C σ hSmooth O P H i (V form)
  let s : ChartL2 := complexFibreAdjointScalarCutoff C σ hSmooth O P A H i (U f)
  have hweak := complexFibreIntegratedAdjointGraph_hasWeakDpartial C σ hSmooth O P A H i g
  change ChartHasWeakDpartial u (e - s) at hweak
  have hu : ∀ᵐ z ∂volume, z ∉ complexFibrePartitionChartCompact C σ hSmooth O P i → u z = 0 :=
    complexFibreFormL2MetricCutoff_support C σ hSmooth O P H i (V form)
  have hv : ∀ᵐ z ∂volume, z ∉ complexFibrePartitionChartCompact C σ hSmooth O P i →
      (e - s) z = 0 := by
    filter_upwards [complexFibreFormL2AdjointCutoffError_support C σ hSmooth O P H i (V form),
      complexFibreAdjointScalarCutoff_support C σ hSmooth O P A H i (U f),
      Lp.coeFn_sub e s] with z he hs hsub hz
    simp only [Pi.sub_apply] at hsub
    have he' : e z = 0 := he hz
    have hs' : s z = 0 := hs hz
    rw [hsub, he', hs', sub_self]
  have hm := ChartHasWeakDpartial.compact_conjugate_holomorphic
    (Ω := complexFibreLineFrameTarget C σ hSmooth O i.val)
    (complexFibrePartitionChartCompact_isCompact C σ hSmooth O P i)
    (complexFibrePartitionChartCompact_subset C σ hSmooth O P i)
    (complexFibreCanonicalUnitCoefficient_analyticOnNhd C σ hSmooth i.val) hweak hu hv
  change ChartHasWeakDpartial
    (complexFibreConjugateUnitChartMultiplier C σ hSmooth P i u)
    (complexFibreConjugateUnitChartMultiplier C σ hSmooth P i (e - s)) at hm
  rw [map_sub] at hm
  dsimp only [u, e, s] at hm
  rw [← complexFibreScalarFormL2PartitionCutoff_eq_conjugate_metric,
    ← complexFibreScalarFormL2PartitionDpartialCutoff_eq_conjugate_error,
    complexFibreAdjointScalarCutoff_conjugate_unit] at hm
  exact hm

/-- The same genuine equation stated on the full actual unbounded-adjoint
domain. No smooth second-domain membership is introduced. -/
theorem complexFibreScalarDbarAdjoint_hasWeakDpartial (i : P.frames)
    (form : (complexFibreScalarDbarAdjoint C σ hSmooth P A).domain) :
    ChartHasWeakDpartial
      (complexFibreScalarFormL2PartitionCutoff C σ hSmooth P i form.val)
      (complexFibreScalarFormL2PartitionDpartialCutoff C σ hSmooth P i form.val -
        complexFibreScalarAreaWeightedChartCutoff C σ hSmooth P A i
          (complexFibreScalarDbarAdjoint C σ hSmooth P A form)) :=
  complexFibreScalarAdjointGraph_hasWeakDpartial C σ hSmooth P A i form.val _
    ((complexFibreScalarDbarAdjoint C σ hSmooth P A).mem_graph form)

end ArithCoh.Archimedean
