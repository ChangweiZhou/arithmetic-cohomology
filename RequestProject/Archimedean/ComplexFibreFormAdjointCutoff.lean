module

public import RequestProject.Archimedean.ComplexFibreFormCutoffBound
public import RequestProject.Archimedean.ChartWeightedAdjointEnergy
public import RequestProject.Archimedean.ChartL2Support

/-!
# The actual bounded cutoff error for global adjoint localization

The multiplier is the complementary derivative of the actual chart partition,
times its original Hermitian coefficient. Its support lies in the actual
partition compact, so the proved reconstruction estimate applies. On every
smooth form the resulting bounded map is exactly (partial chi) H omega.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance formAdjointCutoffPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- The literal fixed multiplier (partial chi_i) H_i. -/
def complexFibreFormAdjointCutoffMultiplier (i : P.frames) :
    𝓓(complexFibreLineFrameTarget C σ hSmooth L i.val, ℂ) :=
  chartMulRealCoefficient (H.weight i.val) (H.smooth i.val)
    (chartDpartial _ (complexFibrePartitionComplexWeightTest C σ hSmooth L P i))

theorem complexFibreFormAdjointCutoffMultiplier_apply (i : P.frames) (z : ℂ) :
    complexFibreFormAdjointCutoffMultiplier C σ hSmooth L P H i z =
      chartDpartial _ (complexFibrePartitionComplexWeightTest C σ hSmooth L P i) z *
        (H.weight i.val z : ℂ) := rfl

theorem complexFibreFormAdjointCutoffMultiplier_tsupport (i : P.frames) :
    tsupport (complexFibreFormAdjointCutoffMultiplier C σ hSmooth L P H i) ⊆
      complexFibrePartitionChartCompact C σ hSmooth L P i := by
  apply (chartMulRealCoefficient_support _ _ _).trans
  apply (chartDpartial_support _).trans
  exact (tsupport_comp_subset (by simp : ((0 : ℝ) : ℂ) = 0)
    (complexFibrePartitionChartWeight C σ hSmooth L P i)).trans
      (complexFibrePartitionChartWeight_tsupport C σ hSmooth L P i)

/-- The concrete smooth cutoff error retains every original form value. -/
def complexFibreFormAdjointCutoffTest (i : P.frames)
    (f : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) :
    𝓓(complexFibreLineFrameTarget C σ hSmooth L i.val, ℂ) :=
  complexFibreFormCutoffTest C σ hSmooth L P i
    (complexFibreFormAdjointCutoffMultiplier C σ hSmooth L P H i) f

theorem complexFibreFormAdjointCutoffTest_apply (i : P.frames)
    (f : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) (z : ℂ) :
    complexFibreFormAdjointCutoffTest C σ hSmooth L P H i f z =
      (chartDpartial _ (complexFibrePartitionComplexWeightTest C σ hSmooth L P i) z *
        (H.weight i.val z : ℂ)) *
          complexFibreOriginalFormCoefficient C σ hSmooth L f i.val z :=
  complexFibreFormCutoffTest_eq_mul_original C σ hSmooth L P i
    (complexFibreFormAdjointCutoffMultiplier C σ hSmooth L P H i) f z

/-- A bounded complex-linear cutoff error on the actual integrated Hilbert space. -/
def complexFibreFormL2AdjointCutoffError (i : P.frames) :
    ComplexFibreFormL2 C σ hSmooth L P H →L[ℂ] ChartL2 :=
  complexFibreFormL2Cutoff C σ hSmooth L P H i
    (complexFibreFormAdjointCutoffMultiplier C σ hSmooth L P H i)

/-- Its smooth value is the original chart L2 class, with no supplied estimate
or abstract comparison replacing the genuine embedding. -/
theorem complexFibreFormL2AdjointCutoffError_ofSmooth (i : P.frames)
    (f : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) :
    complexFibreFormL2AdjointCutoffError C σ hSmooth L P H i
      (complexFibreSmoothFormToL2 C σ hSmooth L P H f) =
      chartTestL2 (complexFibreFormAdjointCutoffTest C σ hSmooth L P H i f) :=
  complexFibreFormL2Cutoff_ofSmooth C σ hSmooth L P H i _
    (complexFibreFormAdjointCutoffMultiplier_tsupport C σ hSmooth L P H i) f

/-- The exact representative of the bounded map on smooth inputs. -/
theorem complexFibreFormL2AdjointCutoffError_ofSmooth_ae (i : P.frames)
    (f : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) :
    (complexFibreFormL2AdjointCutoffError C σ hSmooth L P H i
      (complexFibreSmoothFormToL2 C σ hSmooth L P H f) : ℂ → ℂ) =ᵐ[volume]
      fun z => (chartDpartial _ (complexFibrePartitionComplexWeightTest C σ hSmooth L P i) z *
        (H.weight i.val z : ℂ)) *
          complexFibreOriginalFormCoefficient C σ hSmooth L f i.val z := by
  rw [complexFibreFormL2AdjointCutoffError_ofSmooth]
  filter_upwards [coeFn_chartTestL2 (complexFibreFormAdjointCutoffTest C σ hSmooth L P H i f)]
    with z hz
  exact hz.trans (complexFibreFormAdjointCutoffTest_apply C σ hSmooth L P H i f z)

/-- The support condition survives Hilbert completion. -/
theorem complexFibreFormL2Cutoff_support (i : P.frames)
    (a : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i.val, ℂ))
    (ha : tsupport a ⊆ complexFibrePartitionChartCompact C σ hSmooth L P i)
    (f : ComplexFibreFormL2 C σ hSmooth L P H) :
    ∀ᵐ z ∂volume, z ∉ complexFibrePartitionChartCompact C σ hSmooth L P i →
      complexFibreFormL2Cutoff C σ hSmooth L P H i a f z = 0 := by
  apply (complexFibreSmoothFormToL2_denseRange C σ hSmooth L P H).induction_on
    (p := fun f => ∀ᵐ z ∂volume, z ∉ complexFibrePartitionChartCompact C σ hSmooth L P i →
      complexFibreFormL2Cutoff C σ hSmooth L P H i a f z = 0) f
  · exact (isClosed_chartL2_supported _
      (complexFibrePartitionChartCompact_isCompact C σ hSmooth L P i).isClosed.measurableSet).preimage
        (complexFibreFormL2Cutoff C σ hSmooth L P H i a).continuous
  · intro g
    rw [complexFibreFormL2Cutoff_ofSmooth C σ hSmooth L P H i a ha g]
    filter_upwards [coeFn_chartTestL2 (complexFibreFormCutoffTest C σ hSmooth L P i a g)]
      with z hz ht
    rw [hz]
    exact image_eq_zero_of_notMem_tsupport (fun hs => ht
      (ha (complexFibreFormCutoffTest_tsupport C σ hSmooth L P i a g hs)))

/-- In particular the actual adjoint cutoff error has the prescribed compact support. -/
theorem complexFibreFormL2AdjointCutoffError_support (i : P.frames)
    (f : ComplexFibreFormL2 C σ hSmooth L P H) :
    ∀ᵐ z ∂volume, z ∉ complexFibrePartitionChartCompact C σ hSmooth L P i →
      complexFibreFormL2AdjointCutoffError C σ hSmooth L P H i f z = 0 :=
  complexFibreFormL2Cutoff_support C σ hSmooth L P H i _
    (complexFibreFormAdjointCutoffMultiplier_tsupport C σ hSmooth L P H i) f

/-- The fixed metric-weighted partition used on the left side of weak adjoint localization. -/
def complexFibreFormMetricCutoffMultiplier (i : P.frames) :
    𝓓(complexFibreLineFrameTarget C σ hSmooth L i.val, ℂ) :=
  chartMulRealCoefficient (H.weight i.val) (H.smooth i.val)
    (complexFibrePartitionComplexWeightTest C σ hSmooth L P i)

theorem complexFibreFormMetricCutoffMultiplier_tsupport (i : P.frames) :
    tsupport (complexFibreFormMetricCutoffMultiplier C σ hSmooth L P H i) ⊆
      complexFibrePartitionChartCompact C σ hSmooth L P i := by
  apply (chartMulRealCoefficient_support _ _ _).trans
  exact (tsupport_comp_subset (by simp : ((0 : ℝ) : ℂ) = 0)
    (complexFibrePartitionChartWeight C σ hSmooth L P i)).trans
      (complexFibrePartitionChartWeight_tsupport C σ hSmooth L P i)

/-- Bounded localization eta ↦ chi_i H_i eta_i on the actual form Hilbert space. -/
def complexFibreFormL2MetricCutoff (i : P.frames) :
    ComplexFibreFormL2 C σ hSmooth L P H →L[ℂ] ChartL2 :=
  complexFibreFormL2Cutoff C σ hSmooth L P H i
    (complexFibreFormMetricCutoffMultiplier C σ hSmooth L P H i)

/-- The two literal smooth constructions agree before taking L2 classes. -/
theorem complexFibreFormMetricCutoffTest_eq (i : P.frames)
    (f : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) :
    complexFibreFormCutoffTest C σ hSmooth L P i
      (complexFibreFormMetricCutoffMultiplier C σ hSmooth L P H i) f =
      chartMulRealCoefficient (H.weight i.val) (H.smooth i.val)
        (complexFibrePartitionFormTest C σ hSmooth L P i f) := by
  apply TestFunction.ext
  intro z
  rw [complexFibreFormCutoffTest_eq_mul_original,
    chartMulRealCoefficient_apply,
    complexFibrePartitionFormTest_eq_weight_original]
  change ((complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) *
    (H.weight i.val z : ℂ)) * _ = _
  rw [Complex.real_smul]
  ring

theorem complexFibreFormL2MetricCutoff_ofSmooth (i : P.frames)
    (f : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) :
    complexFibreFormL2MetricCutoff C σ hSmooth L P H i
      (complexFibreSmoothFormToL2 C σ hSmooth L P H f) =
      chartTestL2 (chartMulRealCoefficient (H.weight i.val) (H.smooth i.val)
        (complexFibrePartitionFormTest C σ hSmooth L P i f)) := by
  change complexFibreFormL2Cutoff C σ hSmooth L P H i _ _ = _
  rw [complexFibreFormL2Cutoff_ofSmooth C σ hSmooth L P H i _
    (complexFibreFormMetricCutoffMultiplier_tsupport C σ hSmooth L P H i),
    complexFibreFormMetricCutoffTest_eq]

theorem complexFibreFormL2MetricCutoff_support (i : P.frames)
    (f : ComplexFibreFormL2 C σ hSmooth L P H) :
    ∀ᵐ z ∂volume, z ∉ complexFibrePartitionChartCompact C σ hSmooth L P i →
      complexFibreFormL2MetricCutoff C σ hSmooth L P H i f z = 0 :=
  complexFibreFormL2Cutoff_support C σ hSmooth L P H i _
    (complexFibreFormMetricCutoffMultiplier_tsupport C σ hSmooth L P H i) f

end ArithCoh.Archimedean
