module

public import RequestProject.Archimedean.ComplexFibreCompletedPartitionErrorTransport
public import RequestProject.Archimedean.ComplexFibreScalarAreaLocalizationComparison

/-!
# Literal scalar representative of the original completed dbar error

Each receiving component is the already identified literal partitioned unit
coefficient. On the genuine overlap its inverse chart returns the same point,
and the actual unit cocycle cancels the transition. The original partition
sum then yields the derivative-of-partition coefficient for every global
scalar L2 class. No division by a partition weight or extra derivative bound
is required.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance complexFibreScalarDbarErrorRepresentativePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance complexFibreScalarDbarErrorRepresentativePointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance complexFibreScalarDbarErrorRepresentativePointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))

/-- The literal receiving-coordinate summand, retaining the genuine overlap
indicator, original transition, and actual inverse-chart representative. -/
def complexFibreScalarPartitionErrorTransportTerm (i j : P.frames)
    (f : ComplexRationalPoint C σ → ℂ) (z : ℂ) : ℂ :=
  (complexFibrePartitionOverlapCompact C σ hSmooth O P i j).indicator
    (complexFibrePartitionErrorMultiplier C σ hSmooth O P i j) z *
      ((complexFibrePartitionChartWeight C σ hSmooth O P j
          (((complexFibreLineFrameChart C σ hSmooth O i.val).symm.trans
            (complexFibreLineFrameChart C σ hSmooth O j.val)) z) : ℝ) : ℂ) *
      complexFibreCanonicalUnitCoefficient C σ hSmooth j.val
        (((complexFibreLineFrameChart C σ hSmooth O i.val).symm.trans
          (complexFibreLineFrameChart C σ hSmooth O j.val)) z) *
      f ((complexFibreLineFrameChart C σ hSmooth O j.val).symm
        (((complexFibreLineFrameChart C σ hSmooth O i.val).symm.trans
          (complexFibreLineFrameChart C σ hSmooth O j.val)) z))

/-- Exact pointwise receiving-weight formula on the original source compact.
Both inverse-point and unit-cocycle identities use the actual overlap. -/
theorem complexFibreScalarPartitionErrorTransportTerm_on_compact
    (i j : P.frames) (f : ComplexRationalPoint C σ → ℂ) {z : ℂ}
    (hz : z ∈ complexFibrePartitionChartCompact C σ hSmooth O P i) :
    complexFibreScalarPartitionErrorTransportTerm C σ hSmooth P i j f z =
      P.weight j ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z) •
        (chartDbar _ (complexFibrePartitionComplexWeightTest C σ hSmooth O P i) z *
          complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z *
          f ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z)) := by
  classical
  let φ := complexFibreLineFrameChart C σ hSmooth O
  let p := (φ i.val).symm z
  have htarget : z ∈ (φ i.val).target :=
    complexFibrePartitionChartCompact_subset C σ hSmooth O P i hz
  have hpi : p ∈ tsupport (P.weight i) := by
    obtain ⟨q, hq, hqz⟩ := hz
    change (φ i.val).symm z ∈ tsupport (P.weight i)
    rw [← hqz, (φ i.val).left_inv (P.support i hq)]
    exact hq
  by_cases hij : z ∈ complexFibrePartitionOverlapCompact C σ hSmooth O P i j
  · have hoverlap : z ∈ ((φ i.val).symm.trans (φ j.val)).source :=
      complexFibrePartitionOverlapCompact_subset_overlap C σ hSmooth O P i j hij
    have hpj : p ∈ (φ j.val).source := hoverlap.2
    have htj : ((φ i.val).symm.trans (φ j.val)) z ∈ (φ j.val).target :=
      (φ j.val).map_source hpj
    have hinv : (φ j.val).symm (((φ i.val).symm.trans (φ j.val)) z) = p :=
      (φ j.val).left_inv hpj
    have hweight : complexFibrePartitionChartWeight C σ hSmooth O P j
        (((φ i.val).symm.trans (φ j.val)) z) = P.weight j p := by
      rw [complexFibrePartitionChartWeight_apply C σ hSmooth O P j htj, hinv]
    have hunit := complexFibreCanonicalUnitCoefficient_overlap C σ hSmooth
      i.val j.val z hoverlap
    unfold complexFibreScalarPartitionErrorTransportTerm
    rw [indicator_of_mem hij, hweight, hinv, hunit]
    unfold complexFibrePartitionErrorMultiplier
    simp only [Complex.real_smul]
    ring
  · have hzero : P.weight j p = 0 := by
      by_contra hn
      exact hij ⟨p, ⟨hpi, subset_tsupport _ (Function.mem_support.mpr hn)⟩,
        (φ i.val).right_inv htarget⟩
    dsimp only [p, φ] at hzero
    simp only [complexFibreScalarPartitionErrorTransportTerm, indicator_of_notMem hij,
      zero_mul, hzero, zero_smul]

/-- The actual half-normalized Wirtinger derivative remains supported in
the original partition compact, including its boundary. -/
theorem complexFibreScalarPartitionDbarWeight_tsupport (i : P.frames) :
    tsupport (chartDbar _ (complexFibrePartitionComplexWeightTest C σ hSmooth O P i)) ⊆
      complexFibrePartitionChartCompact C σ hSmooth O P i := by
  intro z hz
  apply complexFibrePartitionChartWeight_tsupport C σ hSmooth O P i
  apply tsupport_comp_subset (by simp : ((0 : ℝ) : ℂ) = 0)
    (complexFibrePartitionChartWeight C σ hSmooth O P i)
  exact chartDbar_support _ (complexFibrePartitionComplexWeightTest C σ hSmooth O P i) hz

/-- Literal pointwise collapse of the finite receiving sum for any scalar
function. Only the original partition sum and unit cocycle enter. -/
theorem complexFibreScalarPartitionErrorTransport_sum (i : P.frames)
    (f : ComplexRationalPoint C σ → ℂ) (z : ℂ) :
    (∑ j : P.frames, complexFibreScalarPartitionErrorTransportTerm C σ hSmooth P i j f z) =
      chartDbar _ (complexFibrePartitionComplexWeightTest C σ hSmooth O P i) z *
        complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z *
        f ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z) := by
  classical
  by_cases hz : z ∈ complexFibrePartitionChartCompact C σ hSmooth O P i
  · calc
      _ = ∑ j : P.frames,
          P.weight j ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z) •
            (chartDbar _ (complexFibrePartitionComplexWeightTest C σ hSmooth O P i) z *
              complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z *
              f ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z)) :=
        Finset.sum_congr rfl (fun j _ =>
          complexFibreScalarPartitionErrorTransportTerm_on_compact C σ hSmooth P i j f hz)
      _ = _ := by rw [← Finset.sum_smul, P.sum_one, one_smul]
  · have hd : chartDbar _ (complexFibrePartitionComplexWeightTest C σ hSmooth O P i) z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => hz
        (complexFibreScalarPartitionDbarWeight_tsupport C σ hSmooth P i ht))
    have hzero : ∀ j : P.frames,
        complexFibreScalarPartitionErrorTransportTerm C σ hSmooth P i j f z = 0 := by
      intro j
      unfold complexFibreScalarPartitionErrorTransportTerm
      by_cases hij : z ∈ complexFibrePartitionOverlapCompact C σ hSmooth O P i j
      · simp only [indicator_of_mem hij, complexFibrePartitionErrorMultiplier, hd, zero_mul]
      · simp only [indicator_of_notMem hij, zero_mul]
    calc
      _ = 0 := Finset.sum_eq_zero (fun j _ => hzero j)
      _ = _ := by rw [hd, zero_mul, zero_mul]

variable (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "E" => Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A)
local notation "U" => LinearIsometryEquiv.symm
  (complexFibreUnitLineScalarAreaL2Equiv C σ hSmooth P A)

/-- Each actual transported receiving coordinate has its literal scalar
representative, as an ordinary-volume a.e. statement. -/
theorem complexFibrePartitionErrorL2Transport_scalar_ae (i j : P.frames) (f : E) :
    complexFibrePartitionErrorL2Transport C σ hSmooth O P i j
      (complexFibreLineL2FiniteCoordinates C σ hSmooth O P A H (U f) j) =ᵐ[volume]
      complexFibreScalarPartitionErrorTransportTerm C σ hSmooth P i j f := by
  have h := complexFibrePartitionErrorL2Transport_ae_of_ae C σ hSmooth O P i j
    (complexFibreLineL2FiniteCoordinates C σ hSmooth O P A H (U f) j)
    (fun z => (complexFibrePartitionChartWeight C σ hSmooth O P j z : ℂ) *
      complexFibreCanonicalUnitCoefficient C σ hSmooth j.val z *
        f ((complexFibreLineFrameChart C σ hSmooth O j.val).symm z))
    (complexFibreLineL2FiniteCoordinates_scalar_ae C σ hSmooth P A j f)
  filter_upwards [h] with z hz
  rw [hz]
  unfold complexFibreScalarPartitionErrorTransportTerm
  ring

/-- The original completed forward error is literally dbar(chi_i) u_i f
on every full scalar area-L2 class, with the existing Wirtinger half intact. -/
theorem complexFibreLineL2DbarError_scalar_ae (i : P.frames) (f : E) :
    complexFibreLineL2DbarError C σ hSmooth O P A H i (U f) =ᵐ[volume]
      fun z => chartDbar _ (complexFibrePartitionComplexWeightTest C σ hSmooth O P i) z *
        complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z *
        f ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z) := by
  classical
  rw [complexFibreLineL2DbarError_eq_sum_transport]
  exact (chartL2_finset_sum_representatives Finset.univ
    (fun j => complexFibrePartitionErrorL2Transport C σ hSmooth O P i j
      (complexFibreLineL2FiniteCoordinates C σ hSmooth O P A H (U f) j))
    (fun j => complexFibreScalarPartitionErrorTransportTerm C σ hSmooth P i j f)
    (fun j _ => complexFibrePartitionErrorL2Transport_scalar_ae C σ hSmooth P A i j f)).trans
      (Eventually.of_forall (complexFibreScalarPartitionErrorTransport_sum C σ hSmooth P i f))

end ArithCoh.Archimedean
