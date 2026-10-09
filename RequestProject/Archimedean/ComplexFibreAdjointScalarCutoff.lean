module

public import RequestProject.Archimedean.ChartL2CompactMultiplier
public import RequestProject.Archimedean.ComplexFibreIntegratedFiniteNorms
public import RequestProject.Archimedean.ComplexFibreGlobalChartTestPairing

/-!
# Actual scalar localization for the global weak adjoint

The bounded map is multiplication by the original area-metric coefficient on
the partition compact, applied to the accepted completed finite coordinate.
Its pairing against every plane test is exactly the global scalar pairing
against the actual partition-cutoff lift, first on smooth sections and then
on the actual Hilbert completion by density.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions ComplexConjugate InnerProductSpace

namespace ArithCoh.Archimedean

/-- The two genuine test functions may have different prescribed open supports. -/
theorem chartTestL2_inner_mixed {Ω Ω' : Opens ℂ}
    (f : 𝓓(Ω, ℂ)) (g : 𝓓(Ω', ℂ)) :
    inner ℂ (chartTestL2 f) (chartTestL2 g) = ∫ z, star (f z) * g z := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_chartTestL2 f, coeFn_chartTestL2 g] with z hf hg
  change inner ℂ (chartTestL2 f z) (chartTestL2 g z) = star (f z) * g z
  rw [hf, hg]
  simp only [RCLike.inner_apply, Complex.star_def, mul_comm]

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance adjointScalarCutoffPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)

/-- The literal test chi_i t, supported in the actual selected frame target. -/
def complexFibreAdjointPlaneCutoffTest (i : P.frames)
    (t : 𝓓((⊤ : Opens ℂ), ℂ)) :
    𝓓(complexFibreLineFrameTarget C σ hSmooth L i.val, ℂ) :=
  chartSupportedComplexCoefficientTest
    (complexFibrePartitionComplexWeightTest C σ hSmooth L P i)
    t t.contDiff.contDiffOn

theorem complexFibreAdjointPlaneCutoffTest_apply (i : P.frames)
    (t : 𝓓((⊤ : Opens ℂ), ℂ)) (z : ℂ) :
    complexFibreAdjointPlaneCutoffTest C σ hSmooth L P i t z =
      (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) * t z := rfl

theorem complexFibreAdjointPlaneCutoffTest_tsupport (i : P.frames)
    (t : 𝓓((⊤ : Opens ℂ), ℂ)) :
    tsupport (complexFibreAdjointPlaneCutoffTest C σ hSmooth L P i t) ⊆
      complexFibrePartitionChartCompact C σ hSmooth L P i := by
  apply tsupport_mul_subset_left.trans
  exact (tsupport_comp_subset (by simp : ((0 : ℝ) : ℂ) = 0)
    (complexFibrePartitionChartWeight C σ hSmooth L P i)).trans
      (complexFibrePartitionChartWeight_tsupport C σ hSmooth L P i)

variable (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

theorem complexFibreAdjointScalarCutoffWeight_continuousOn (i : P.frames) :
    ContinuousOn (fun z => ((A.weight i.val z * H.weight i.val z : ℝ) : ℂ))
      (complexFibrePartitionChartCompact C σ hSmooth L P i) :=
  Complex.continuous_ofReal.comp_continuousOn
    (((A.smooth i.val).continuousOn.mul (H.smooth i.val).continuousOn).mono
      (complexFibrePartitionChartCompact_subset C σ hSmooth L P i))

/-- Multiplication by the original A_i H_i on the actual compact carrier. -/
def complexFibreAdjointScalarCutoffMultiplier (i : P.frames) : ChartL2 →L[ℂ] ChartL2 :=
  chartL2CompactMultiplier
    (complexFibrePartitionChartCompact C σ hSmooth L P i)
    (complexFibrePartitionChartCompact_isCompact C σ hSmooth L P i)
    (fun z => ((A.weight i.val z * H.weight i.val z : ℝ) : ℂ))
    (complexFibreAdjointScalarCutoffWeight_continuousOn C σ hSmooth L P A H i)

theorem complexFibreAdjointScalarCutoffMultiplier_ae (i : P.frames) (u : ChartL2) :
    (complexFibreAdjointScalarCutoffMultiplier C σ hSmooth L P A H i u : ℂ → ℂ) =ᵐ[volume]
      fun z => (complexFibrePartitionChartCompact C σ hSmooth L P i).indicator
        (fun w => ((A.weight i.val w * H.weight i.val w : ℝ) : ℂ)) z * u z :=
  coeFn_chartL2CompactMultiplier _ _ _ _ u

/-- The concrete bounded scalar coordinate Z_i f = A_i H_i chi_i f_i. -/
def complexFibreAdjointScalarCutoff (i : P.frames) :
    ComplexFibreLineL2 C σ hSmooth L P A H →L[ℂ] ChartL2 :=
  (complexFibreAdjointScalarCutoffMultiplier C σ hSmooth L P A H i).comp
    ((ContinuousLinearMap.proj i).comp
      (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H))

theorem complexFibreAdjointScalarCutoff_apply (i : P.frames)
    (f : ComplexFibreLineL2 C σ hSmooth L P A H) :
    complexFibreAdjointScalarCutoff C σ hSmooth L P A H i f =
      complexFibreAdjointScalarCutoffMultiplier C σ hSmooth L P A H i
        (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f i) := rfl

/-- The smooth value uses the literal original coefficient, with no representative choice. -/
theorem complexFibreAdjointScalarCutoff_smooth_ae (i : P.frames)
    (f : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    (complexFibreAdjointScalarCutoff C σ hSmooth L P A H i
      (complexFibreLineL2Embedding C σ hSmooth L P A H f) : ℂ → ℂ) =ᵐ[volume]
      fun z => ((A.weight i.val z * H.weight i.val z : ℝ) : ℂ) *
        (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) *
        complexFibreOriginalLineCoefficient C σ hSmooth L
          (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f) i.val z := by
  rw [complexFibreAdjointScalarCutoff_apply, complexFibreLineL2FiniteCoordinates_coe]
  let s := complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f
  change (complexFibreAdjointScalarCutoffMultiplier C σ hSmooth L P A H i
    (chartTestL2 (complexFibrePartitionCoefficientTest C σ hSmooth L P i s)) : ℂ → ℂ) =ᵐ[volume] _
  filter_upwards [complexFibreAdjointScalarCutoffMultiplier_ae C σ hSmooth L P A H i
      (chartTestL2 (complexFibrePartitionCoefficientTest C σ hSmooth L P i s)),
    coeFn_chartTestL2 (complexFibrePartitionCoefficientTest C σ hSmooth L P i s)] with z hm hs
  rw [hm, hs, complexFibrePartitionCoefficientTest_eq_weight_original, Complex.real_smul]
  by_cases hz : z ∈ complexFibrePartitionChartCompact C σ hSmooth L P i
  · rw [indicator_of_mem hz]
    exact (mul_assoc _ _ _).symm
  · have hχ : complexFibrePartitionChartWeight C σ hSmooth L P i z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => hz
        (complexFibrePartitionChartWeight_tsupport C σ hSmooth L P i ht))
    simp only [indicator_of_notMem hz, hχ, Complex.ofReal_zero, zero_mul, mul_zero]

/-- The concrete scalar map remains supported in the actual partition compact. -/
theorem complexFibreAdjointScalarCutoff_support (i : P.frames)
    (f : ComplexFibreLineL2 C σ hSmooth L P A H) :
    ∀ᵐ z ∂volume, z ∉ complexFibrePartitionChartCompact C σ hSmooth L P i →
      complexFibreAdjointScalarCutoff C σ hSmooth L P A H i f z = 0 :=
  chartL2CompactMultiplier_supported
    (complexFibrePartitionChartCompact C σ hSmooth L P i)
    (complexFibrePartitionChartCompact_isCompact C σ hSmooth L P i)
    (fun z => ((A.weight i.val z * H.weight i.val z : ℝ) : ℂ))
    (complexFibreAdjointScalarCutoffWeight_continuousOn C σ hSmooth L P A H i)
    (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f i)

/-- Exact scalar pairing on the dense actual smooth carrier. -/
theorem complexFibreAdjointScalarCutoff_smooth_pairing (i : P.frames)
    (t : 𝓓((⊤ : Opens ℂ), ℂ))
    (f : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    inner ℂ (complexFibreLineL2Embedding C σ hSmooth L P A H
      ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm
        (complexFibreGlobalChartTest C σ hSmooth L i.val
          (complexFibreAdjointPlaneCutoffTest C σ hSmooth L P i t))))
      (complexFibreLineL2Embedding C σ hSmooth L P A H f) =
      inner ℂ (chartTestL2 t) (complexFibreAdjointScalarCutoff C σ hSmooth L P A H i
        (complexFibreLineL2Embedding C σ hSmooth L P A H f)) := by
  rw [complexFibreLineL2Embedding_inner, LinearEquiv.apply_symm_apply,
    complexFibreIntegratedLinePairing_globalChartTest, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_chartTestL2 t,
    complexFibreAdjointScalarCutoff_smooth_ae C σ hSmooth L P A H i f] with z ht hf
  change ((A.weight i.val z * H.weight i.val z : ℝ) : ℂ) *
    star (complexFibreAdjointPlaneCutoffTest C σ hSmooth L P i t z) *
      complexFibreOriginalLineCoefficient C σ hSmooth L
        (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f) i.val z =
    inner ℂ (chartTestL2 t z) (complexFibreAdjointScalarCutoff C σ hSmooth L P A H i
      (complexFibreLineL2Embedding C σ hSmooth L P A H f) z)
  rw [ht, hf, complexFibreAdjointPlaneCutoffTest_apply]
  simp only [star_mul, RCLike.inner_apply, Complex.star_def, Complex.conj_ofReal]
  ring

/-- Every completed scalar satisfies the exact pairing against the actual cutoff lift. -/
theorem complexFibreAdjointScalarCutoff_pairing (i : P.frames)
    (t : 𝓓((⊤ : Opens ℂ), ℂ))
    (f : ComplexFibreLineL2 C σ hSmooth L P A H) :
    inner ℂ (complexFibreLineL2Embedding C σ hSmooth L P A H
      ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm
        (complexFibreGlobalChartTest C σ hSmooth L i.val
          (complexFibreAdjointPlaneCutoffTest C σ hSmooth L P i t)))) f =
      inner ℂ (chartTestL2 t)
        (complexFibreAdjointScalarCutoff C σ hSmooth L P A H i f) := by
  apply (complexFibreLineL2Embedding_denseRange C σ hSmooth L P A H).induction_on
    (p := fun f => inner ℂ (complexFibreLineL2Embedding C σ hSmooth L P A H
      ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm
        (complexFibreGlobalChartTest C σ hSmooth L i.val
          (complexFibreAdjointPlaneCutoffTest C σ hSmooth L P i t)))) f =
      inner ℂ (chartTestL2 t)
        (complexFibreAdjointScalarCutoff C σ hSmooth L P A H i f)) f
  · exact isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner (complexFibreAdjointScalarCutoff C σ hSmooth L P A H i).continuous)
  · exact complexFibreAdjointScalarCutoff_smooth_pairing C σ hSmooth L P A H i t

end ArithCoh.Archimedean
