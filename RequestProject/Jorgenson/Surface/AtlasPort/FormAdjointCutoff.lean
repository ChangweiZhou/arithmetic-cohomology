module

public import RequestProject.Jorgenson.Surface.AtlasPort.FormCutoffBound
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

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

/-- The literal fixed multiplier (partial chi_i) H_i. -/
def complexFibreFormAdjointCutoffMultiplier (i : P.frames) :
    𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ) :=
  chartMulRealCoefficient (H.weight i.val) (H.smooth i.val)
    (chartDpartial _ (complexFibrePartitionComplexWeightTest 𝔛 P i))

theorem complexFibreFormAdjointCutoffMultiplier_apply (i : P.frames) (z : ℂ) :
    complexFibreFormAdjointCutoffMultiplier 𝔛 P H i z =
      chartDpartial _ (complexFibrePartitionComplexWeightTest 𝔛 P i) z *
        (H.weight i.val z : ℂ) := rfl

theorem complexFibreFormAdjointCutoffMultiplier_tsupport (i : P.frames) :
    tsupport (complexFibreFormAdjointCutoffMultiplier 𝔛 P H i) ⊆
      complexFibrePartitionChartCompact 𝔛 P i := by
  apply (chartMulRealCoefficient_support _ _ _).trans
  apply (chartDpartial_support _).trans
  exact (tsupport_comp_subset (by simp : ((0 : ℝ) : ℂ) = 0)
    (complexFibrePartitionChartWeight 𝔛 P i)).trans
      (complexFibrePartitionChartWeight_tsupport 𝔛 P i)

/-- The concrete smooth cutoff error retains every original form value. -/
def complexFibreFormAdjointCutoffTest (i : P.frames)
    (f : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) :
    𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ) :=
  complexFibreFormCutoffTest 𝔛 P i
    (complexFibreFormAdjointCutoffMultiplier 𝔛 P H i) f

theorem complexFibreFormAdjointCutoffTest_apply (i : P.frames)
    (f : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) (z : ℂ) :
    complexFibreFormAdjointCutoffTest 𝔛 P H i f z =
      (chartDpartial _ (complexFibrePartitionComplexWeightTest 𝔛 P i) z *
        (H.weight i.val z : ℂ)) *
          complexFibreOriginalFormCoefficient 𝔛 f i.val z :=
  complexFibreFormCutoffTest_eq_mul_original 𝔛 P i
    (complexFibreFormAdjointCutoffMultiplier 𝔛 P H i) f z

/-- A bounded complex-linear cutoff error on the actual integrated Hilbert space. -/
def complexFibreFormL2AdjointCutoffError (i : P.frames) :
    ComplexFibreFormL2 𝔛 P H →L[ℂ] ChartL2 :=
  complexFibreFormL2Cutoff 𝔛 P H i
    (complexFibreFormAdjointCutoffMultiplier 𝔛 P H i)

/-- Its smooth value is the original chart L2 class, with no supplied estimate
or abstract comparison replacing the genuine embedding. -/
theorem complexFibreFormL2AdjointCutoffError_ofSmooth (i : P.frames)
    (f : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) :
    complexFibreFormL2AdjointCutoffError 𝔛 P H i
      (complexFibreSmoothFormToL2 𝔛 P H f) =
      chartTestL2 (complexFibreFormAdjointCutoffTest 𝔛 P H i f) :=
  complexFibreFormL2Cutoff_ofSmooth 𝔛 P H i _
    (complexFibreFormAdjointCutoffMultiplier_tsupport 𝔛 P H i) f

/-- The exact representative of the bounded map on smooth inputs. -/
theorem complexFibreFormL2AdjointCutoffError_ofSmooth_ae (i : P.frames)
    (f : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) :
    (complexFibreFormL2AdjointCutoffError 𝔛 P H i
      (complexFibreSmoothFormToL2 𝔛 P H f) : ℂ → ℂ) =ᵐ[volume]
      fun z => (chartDpartial _ (complexFibrePartitionComplexWeightTest 𝔛 P i) z *
        (H.weight i.val z : ℂ)) *
          complexFibreOriginalFormCoefficient 𝔛 f i.val z := by
  rw [complexFibreFormL2AdjointCutoffError_ofSmooth]
  filter_upwards [coeFn_chartTestL2 (complexFibreFormAdjointCutoffTest 𝔛 P H i f)]
    with z hz
  exact hz.trans (complexFibreFormAdjointCutoffTest_apply 𝔛 P H i f z)

/-- The support condition survives Hilbert completion. -/
theorem complexFibreFormL2Cutoff_support (i : P.frames)
    (a : 𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ))
    (ha : tsupport a ⊆ complexFibrePartitionChartCompact 𝔛 P i)
    (f : ComplexFibreFormL2 𝔛 P H) :
    ∀ᵐ z ∂volume, z ∉ complexFibrePartitionChartCompact 𝔛 P i →
      complexFibreFormL2Cutoff 𝔛 P H i a f z = 0 := by
  apply (complexFibreSmoothFormToL2_denseRange 𝔛 P H).induction_on
    (p := fun f => ∀ᵐ z ∂volume, z ∉ complexFibrePartitionChartCompact 𝔛 P i →
      complexFibreFormL2Cutoff 𝔛 P H i a f z = 0) f
  · exact (isClosed_chartL2_supported _
      (complexFibrePartitionChartCompact_isCompact 𝔛 P i).isClosed.measurableSet).preimage
        (complexFibreFormL2Cutoff 𝔛 P H i a).continuous
  · intro g
    rw [complexFibreFormL2Cutoff_ofSmooth 𝔛 P H i a ha g]
    filter_upwards [coeFn_chartTestL2 (complexFibreFormCutoffTest 𝔛 P i a g)]
      with z hz ht
    rw [hz]
    exact image_eq_zero_of_notMem_tsupport (fun hs => ht
      (ha (complexFibreFormCutoffTest_tsupport 𝔛 P i a g hs)))

/-- In particular the actual adjoint cutoff error has the prescribed compact support. -/
theorem complexFibreFormL2AdjointCutoffError_support (i : P.frames)
    (f : ComplexFibreFormL2 𝔛 P H) :
    ∀ᵐ z ∂volume, z ∉ complexFibrePartitionChartCompact 𝔛 P i →
      complexFibreFormL2AdjointCutoffError 𝔛 P H i f z = 0 :=
  complexFibreFormL2Cutoff_support 𝔛 P H i _
    (complexFibreFormAdjointCutoffMultiplier_tsupport 𝔛 P H i) f

/-- The fixed metric-weighted partition used on the left side of weak adjoint localization. -/
def complexFibreFormMetricCutoffMultiplier (i : P.frames) :
    𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ) :=
  chartMulRealCoefficient (H.weight i.val) (H.smooth i.val)
    (complexFibrePartitionComplexWeightTest 𝔛 P i)

theorem complexFibreFormMetricCutoffMultiplier_tsupport (i : P.frames) :
    tsupport (complexFibreFormMetricCutoffMultiplier 𝔛 P H i) ⊆
      complexFibrePartitionChartCompact 𝔛 P i := by
  apply (chartMulRealCoefficient_support _ _ _).trans
  exact (tsupport_comp_subset (by simp : ((0 : ℝ) : ℂ) = 0)
    (complexFibrePartitionChartWeight 𝔛 P i)).trans
      (complexFibrePartitionChartWeight_tsupport 𝔛 P i)

/-- Bounded localization eta ↦ chi_i H_i eta_i on the actual form Hilbert space. -/
def complexFibreFormL2MetricCutoff (i : P.frames) :
    ComplexFibreFormL2 𝔛 P H →L[ℂ] ChartL2 :=
  complexFibreFormL2Cutoff 𝔛 P H i
    (complexFibreFormMetricCutoffMultiplier 𝔛 P H i)

/-- The two literal smooth constructions agree before taking L2 classes. -/
theorem complexFibreFormMetricCutoffTest_eq (i : P.frames)
    (f : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) :
    complexFibreFormCutoffTest 𝔛 P i
      (complexFibreFormMetricCutoffMultiplier 𝔛 P H i) f =
      chartMulRealCoefficient (H.weight i.val) (H.smooth i.val)
        (complexFibrePartitionFormTest 𝔛 P i f) := by
  apply TestFunction.ext
  intro z
  rw [complexFibreFormCutoffTest_eq_mul_original,
    chartMulRealCoefficient_apply,
    complexFibrePartitionFormTest_eq_weight_original]
  change ((complexFibrePartitionChartWeight 𝔛 P i z : ℂ) *
    (H.weight i.val z : ℂ)) * _ = _
  rw [Complex.real_smul]
  ring

theorem complexFibreFormL2MetricCutoff_ofSmooth (i : P.frames)
    (f : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) :
    complexFibreFormL2MetricCutoff 𝔛 P H i
      (complexFibreSmoothFormToL2 𝔛 P H f) =
      chartTestL2 (chartMulRealCoefficient (H.weight i.val) (H.smooth i.val)
        (complexFibrePartitionFormTest 𝔛 P i f)) := by
  change complexFibreFormL2Cutoff 𝔛 P H i _ _ = _
  rw [complexFibreFormL2Cutoff_ofSmooth 𝔛 P H i _
    (complexFibreFormMetricCutoffMultiplier_tsupport 𝔛 P H i),
    complexFibreFormMetricCutoffTest_eq]

theorem complexFibreFormL2MetricCutoff_support (i : P.frames)
    (f : ComplexFibreFormL2 𝔛 P H) :
    ∀ᵐ z ∂volume, z ∉ complexFibrePartitionChartCompact 𝔛 P i →
      complexFibreFormL2MetricCutoff 𝔛 P H i f z = 0 :=
  complexFibreFormL2Cutoff_support 𝔛 P H i _
    (complexFibreFormMetricCutoffMultiplier_tsupport 𝔛 P H i) f

end ArithCoh.Archimedean.AtlasPort