module

public import RequestProject.Archimedean.ComplexFibreScalarL2Multiplier
public import RequestProject.Archimedean.ComplexFibreLineL2SmoothReconstruction

/-! Finite-coordinate covariance of literal scalar L2 multiplication on
original canonical-unit sections. Density transports the proved smooth formula. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set
open ArithCoh.Curves
open scoped Topology ContDiff
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance scalarMultiplierCoordinatesPointTopology : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance scalarMultiplierCoordinatesPointMeasurable : MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance scalarMultiplierCoordinatesPointBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "L" => ComplexFibreLineL2 C σ hSmooth O P A H
local notation "Co" => complexFibreLineL2FiniteCoordinates C σ hSmooth O P A H

/-- The genuine scalar coefficient is bounded on the original compact chart carrier. -/
theorem complexFibreSmoothScalar_continuousOn_chartCompact
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) (i : P.frames) :
    ContinuousOn (fun z => f.val ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z))
      (complexFibrePartitionChartCompact C σ hSmooth O P i) :=
  (complexFibreSmoothScalar_continuous C σ hSmooth f).comp_continuousOn
    ((complexFibreLineFrameChart C σ hSmooth O i.val).continuousOn_symm.mono
      (complexFibrePartitionChartCompact_subset C σ hSmooth O P i))

/-- The concrete chart-side multiplication operator. -/
def complexFibreScalarChartL2Multiplier
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) (i : P.frames) :
    ChartL2 →L[ℂ] ChartL2 :=
  chartL2CompactMultiplier (complexFibrePartitionChartCompact C σ hSmooth O P i)
    (complexFibrePartitionChartCompact_isCompact C σ hSmooth O P i)
    (fun z => f.val ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z))
    (complexFibreSmoothScalar_continuousOn_chartCompact C σ hSmooth P f i)

/-- Pointwise chart multiplication for the original scalar unit core. -/
theorem complexFibreScalarPartitionCoefficientTest_mul
    (f g : complexFibreSmoothScalarSubmodule C σ hSmooth) (i : P.frames) (z : ℂ) :
    complexFibrePartitionCoefficientTest C σ hSmooth O P i
      (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth
        (complexFibreSmoothScalarMul C σ hSmooth f g)) z =
      (complexFibrePartitionChartCompact C σ hSmooth O P i).indicator
        (fun w => f.val ((complexFibreLineFrameChart C σ hSmooth O i.val).symm w)) z *
      complexFibrePartitionCoefficientTest C σ hSmooth O P i
        (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth g) z := by
  classical
  by_cases hz : z ∈ complexFibrePartitionChartCompact C σ hSmooth O P i
  · have ht := complexFibrePartitionChartCompact_subset C σ hSmooth O P i hz
    rw [indicator_of_mem hz,
      complexFibrePartitionCoefficientTest_apply C σ hSmooth O P i _ ht,
      complexFibrePartitionCoefficientTest_apply C σ hSmooth O P i _ ht]
    change (P.weight i ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z) : ℂ) *
      (complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z *
        (f.val ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z) *
          g.val ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z))) =
      f.val ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z) *
        ((P.weight i ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z) : ℂ) *
          (complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z *
            g.val ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z)))
    ring
  · rw [indicator_of_notMem hz, zero_mul]
    exact image_eq_zero_of_notMem_tsupport (fun hs => hz
      (complexFibrePartitionCoefficientTest_tsupport C σ hSmooth O P i _ hs))

/-- The exact covariance identity on original smooth scalar inputs. -/
theorem complexFibreUnitLineL2ScalarMultiplier_coordinates_smooth
    (f g : complexFibreSmoothScalarSubmodule C σ hSmooth) (i : P.frames) :
    Co (complexFibreUnitLineL2ScalarMultiplier C σ hSmooth P A f
      (complexFibreLineL2Embedding C σ hSmooth O P A H
        ((complexFibreLineEnergySectionEquiv C σ hSmooth O P A H).symm
          (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth g)))) i =
      complexFibreScalarChartL2Multiplier C σ hSmooth P f i
        (Co (complexFibreLineL2Embedding C σ hSmooth O P A H
          ((complexFibreLineEnergySectionEquiv C σ hSmooth O P A H).symm
            (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth g))) i) := by
  rw [complexFibreUnitLineL2ScalarMultiplier_smooth,
    complexFibreLineL2FiniteCoordinates_coe, complexFibreLineL2FiniteCoordinates_coe,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  change chartTestL2 (complexFibrePartitionCoefficientTest C σ hSmooth O P i
      (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth
        (complexFibreSmoothScalarMul C σ hSmooth f g))) =
    complexFibreScalarChartL2Multiplier C σ hSmooth P f i
      (chartTestL2 (complexFibrePartitionCoefficientTest C σ hSmooth O P i
        (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth g)))
  apply Lp.ext
  filter_upwards [coeFn_chartTestL2 (complexFibrePartitionCoefficientTest C σ hSmooth O P i
      (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth
        (complexFibreSmoothScalarMul C σ hSmooth f g))),
    coeFn_chartL2CompactMultiplier (complexFibrePartitionChartCompact C σ hSmooth O P i)
      (complexFibrePartitionChartCompact_isCompact C σ hSmooth O P i)
      (fun z => f.val ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z))
      (complexFibreSmoothScalar_continuousOn_chartCompact C σ hSmooth P f i)
      (chartTestL2 (complexFibrePartitionCoefficientTest C σ hSmooth O P i
        (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth g))),
    coeFn_chartTestL2 (complexFibrePartitionCoefficientTest C σ hSmooth O P i
      (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth g))] with z hfg hm hg
  unfold complexFibreScalarChartL2Multiplier
  rw [hfg, hm, hg]
  exact complexFibreScalarPartitionCoefficientTest_mul C σ hSmooth P f g i z

/-- Continuity and the proved density of the original smooth core extend
covariance to every element of the actual unit-line completion. -/
theorem complexFibreUnitLineL2ScalarMultiplier_coordinates
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) (i : P.frames) (u : L) :
    Co (complexFibreUnitLineL2ScalarMultiplier C σ hSmooth P A f u) i =
      complexFibreScalarChartL2Multiplier C σ hSmooth P f i (Co u i) := by
  let T : L →L[ℂ] ChartL2 := (ContinuousLinearMap.proj i).comp Co
  let M := complexFibreUnitLineL2ScalarMultiplier C σ hSmooth P A f
  let N := complexFibreScalarChartL2Multiplier C σ hSmooth P f i
  apply (complexFibreLineL2Embedding_denseRange C σ hSmooth O P A H).induction_on
    (p := fun u => T (M u) = N (T u)) u
  · exact isClosed_eq (T.continuous.comp M.continuous) (N.continuous.comp T.continuous)
  · intro s
    obtain ⟨g, hg⟩ := (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth).surjective
      (complexFibreLineEnergySectionEquiv C σ hSmooth O P A H s)
    have hs : (complexFibreLineEnergySectionEquiv C σ hSmooth O P A H).symm
        (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth g) = s := by
      rw [hg, LinearEquiv.symm_apply_apply]
    rw [← hs]
    exact complexFibreUnitLineL2ScalarMultiplier_coordinates_smooth C σ hSmooth P A f g i

/-- On the full original positive target, covariance has the untruncated
literal smooth scalar as multiplier. -/
theorem complexFibreUnitLineL2ScalarMultiplier_coordinates_ae
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) (i : P.frames) (u : L) :
    ∀ᵐ z ∂volume, z ∈ complexFibrePartitionPositiveTarget C σ hSmooth O P i →
      Co (complexFibreUnitLineL2ScalarMultiplier C σ hSmooth P A f u) i z =
        f.val ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z) * Co u i z := by
  rw [complexFibreUnitLineL2ScalarMultiplier_coordinates]
  filter_upwards [coeFn_chartL2CompactMultiplier
    (complexFibrePartitionChartCompact C σ hSmooth O P i)
    (complexFibrePartitionChartCompact_isCompact C σ hSmooth O P i)
    (fun z => f.val ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z))
    (complexFibreSmoothScalar_continuousOn_chartCompact C σ hSmooth P f i) (Co u i)]
    with z hz
  intro hpos
  have hK : z ∈ complexFibrePartitionChartCompact C σ hSmooth O P i := by
    apply complexFibrePartitionChartWeight_tsupport C σ hSmooth O P i
    apply subset_tsupport
    rw [Function.mem_support, complexFibrePartitionChartWeight_apply C σ hSmooth O P i hpos.1]
    exact hpos.2.ne'
  unfold complexFibreScalarChartL2Multiplier
  rw [hz, indicator_of_mem hK]

end ArithCoh.Archimedean
end
