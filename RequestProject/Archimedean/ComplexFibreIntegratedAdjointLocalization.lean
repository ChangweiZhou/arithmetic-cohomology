module

public import RequestProject.Archimedean.ComplexFibreIntegratedAdjointGraph
public import RequestProject.Archimedean.ComplexFibreAdjointScalarCutoff
public import RequestProject.Archimedean.ComplexFibreGlobalChartTestFormPairing
public import RequestProject.Archimedean.ComplexFibreFormAdjointCutoff
public import RequestProject.Archimedean.ChartDpartialWeakCore

/-!
# Actual localization of the genuine global Hilbert adjoint

The test is the constructed global lift of chi_i times an arbitrary plane
test. The proved mixed-pairing identities and the literal product rule give
the local weak partial equation. Both mixed pairings extend by the actual
dense Hilbert embeddings. Thus the weak equation is a consequence of the
Mathlib adjoint identity, not a compatibility assumption on another operator.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedAdjointLocalizationPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- Reality of the original partition converts its dbar into its partial. -/
theorem complexFibrePartitionComplexWeightTest_dpartial (i : P.frames) (z : ℂ) :
    chartDpartial _ (complexFibrePartitionComplexWeightTest C σ hSmooth L P i) z =
      star (localDbar (complexFibrePartitionComplexWeightTest C σ hSmooth L P i) z) := by
  have hc : chartConj _ (complexFibrePartitionComplexWeightTest C σ hSmooth L P i) =
      complexFibrePartitionComplexWeightTest C σ hSmooth L P i := by
    apply TestFunction.ext
    intro w
    change star ((complexFibrePartitionChartWeight C σ hSmooth L P i w : ℝ) : ℂ) =
      (complexFibrePartitionChartWeight C σ hSmooth L P i w : ℂ)
    simp only [Complex.star_def, Complex.conj_ofReal]
  rw [chartDpartial_eq_conj_dbar_conj, hc, chartConj_apply, chartDbar_apply]

/-- The actual cutoff of every plane test obeys the literal Leibniz rule. -/
theorem complexFibreAdjointPlaneCutoffTest_dbar (i : P.frames)
    (t : 𝓓((⊤ : Opens ℂ), ℂ)) (z : ℂ) :
    localDbar (complexFibreAdjointPlaneCutoffTest C σ hSmooth L P i t) z =
      localDbar (complexFibrePartitionComplexWeightTest C σ hSmooth L P i) z * t z +
        (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) * localDbar t z := by
  exact localDbar_mul
    ((complexFibrePartitionComplexWeightTest C σ hSmooth L P i).contDiff.differentiable
      (by simp) z)
    (t.contDiff.differentiable (by simp) z)

/-- On smooth forms, exact chart pairing plus the product rule gives both
local terms with their actual metric and partition coefficients. -/
theorem complexFibreAdjointFormCutoff_pairing_smooth (i : P.frames)
    (t : 𝓓((⊤ : Opens ℂ), ℂ))
    (η : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) :
    inner ℂ
      (complexFibreSmoothFormToL2 C σ hSmooth L P H
        (complexFibreOpenLineDbar C σ hSmooth L ⊤
          (complexFibreGlobalChartTest C σ hSmooth L i.val
            (complexFibreAdjointPlaneCutoffTest C σ hSmooth L P i t))))
      (complexFibreSmoothFormToL2 C σ hSmooth L P H η) =
      inner ℂ (chartTestL2 t)
        (complexFibreFormL2AdjointCutoffError C σ hSmooth L P H i
          (complexFibreSmoothFormToL2 C σ hSmooth L P H η)) +
      inner ℂ (chartTestL2 (chartDbar ⊤ t))
        (complexFibreFormL2MetricCutoff C σ hSmooth L P H i
          (complexFibreSmoothFormToL2 C σ hSmooth L P H η)) := by
  rw [complexFibreSmoothFormToL2_inner,
    complexFibreIntegratedFormPairing_globalChartTest_dbar,
    complexFibreFormL2AdjointCutoffError_ofSmooth,
    complexFibreFormL2MetricCutoff_ofSmooth,
    chartTestL2_inner_mixed, chartTestL2_inner_mixed]
  rw [← integral_add
    (chartTest_conj_mul_integrable t
      (complexFibreFormAdjointCutoffTest C σ hSmooth L P H i η).contDiff.continuous.continuousOn)
    (chartTest_conj_mul_integrable (chartDbar ⊤ t)
      (chartMulRealCoefficient (H.weight i.val) (H.smooth i.val)
        (complexFibrePartitionFormTest C σ hSmooth L P i η)).contDiff.continuous.continuousOn)]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [complexFibreAdjointPlaneCutoffTest_dbar, complexFibreFormAdjointCutoffTest_apply,
    complexFibrePartitionComplexWeightTest_dpartial, chartMulRealCoefficient_apply,
    complexFibrePartitionFormTest_eq_weight_original, chartDbar_apply]
  simp only [star_add, star_mul, Complex.real_smul, Complex.star_def, Complex.conj_ofReal]
  ring

/-- Both sides are continuous in the genuine form completion, so the exact
smooth equality holds for every L2 form. -/
theorem complexFibreAdjointFormCutoff_pairing (i : P.frames)
    (t : 𝓓((⊤ : Opens ℂ), ℂ))
    (η : ComplexFibreFormL2 C σ hSmooth L P H) :
    inner ℂ
      (complexFibreSmoothFormToL2 C σ hSmooth L P H
        (complexFibreOpenLineDbar C σ hSmooth L ⊤
          (complexFibreGlobalChartTest C σ hSmooth L i.val
            (complexFibreAdjointPlaneCutoffTest C σ hSmooth L P i t)))) η =
      inner ℂ (chartTestL2 t)
        (complexFibreFormL2AdjointCutoffError C σ hSmooth L P H i η) +
      inner ℂ (chartTestL2 (chartDbar ⊤ t))
        (complexFibreFormL2MetricCutoff C σ hSmooth L P H i η) := by
  apply (complexFibreSmoothFormToL2_denseRange C σ hSmooth L P H).induction_on
    (p := fun η => inner ℂ
      (complexFibreSmoothFormToL2 C σ hSmooth L P H
        (complexFibreOpenLineDbar C σ hSmooth L ⊤
          (complexFibreGlobalChartTest C σ hSmooth L i.val
            (complexFibreAdjointPlaneCutoffTest C σ hSmooth L P i t)))) η =
      inner ℂ (chartTestL2 t)
        (complexFibreFormL2AdjointCutoffError C σ hSmooth L P H i η) +
      inner ℂ (chartTestL2 (chartDbar ⊤ t))
        (complexFibreFormL2MetricCutoff C σ hSmooth L P H i η)) η
  · exact isClosed_eq (continuous_const.inner continuous_id)
      ((continuous_const.inner
        (complexFibreFormL2AdjointCutoffError C σ hSmooth L P H i).continuous).add
        (continuous_const.inner (complexFibreFormL2MetricCutoff C σ hSmooth L P H i).continuous))
  · exact complexFibreAdjointFormCutoff_pairing_smooth C σ hSmooth L P H i t

/-- The localized derivative of the actual global adjoint graph: the error
minus the actual area-metric scalar coefficient. -/
def complexFibreIntegratedAdjointLocalDerivative (i : P.frames) :
    complexFibreIntegratedAdjointGraph C σ hSmooth L P A H →L[ℂ] ChartL2 :=
  (complexFibreFormL2AdjointCutoffError C σ hSmooth L P H i).comp
      (complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H) -
    (complexFibreAdjointScalarCutoff C σ hSmooth L P A H i).comp
      (complexFibreIntegratedAdjointGraphDerivative C σ hSmooth L P A H)

/-- The genuine global adjoint implies the exact local weak partial equation. -/
theorem complexFibreIntegratedAdjointGraph_hasWeakDpartial (i : P.frames)
    (g : complexFibreIntegratedAdjointGraph C σ hSmooth L P A H) :
    ChartHasWeakDpartial
      (complexFibreFormL2MetricCutoff C σ hSmooth L P H i
        (complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H g))
      (complexFibreIntegratedAdjointLocalDerivative C σ hSmooth L P A H i g) := by
  intro t
  let s : ComplexFibreLineEnergySection C σ hSmooth L P A H :=
    (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm
      (complexFibreGlobalChartTest C σ hSmooth L i.val
        (complexFibreAdjointPlaneCutoffTest C σ hSmooth L P i t))
  let T := complexFibreIntegratedDbarOperator C σ hSmooth L P A H
  have h := LinearPMap.adjoint_isFormalAdjoint («T» := T)
    (complexFibreIntegratedDbarOperator_denseDomain C σ hSmooth L P A H)
    ⟨complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H g,
      complexFibreIntegratedAdjointGraphInput_mem_domain C σ hSmooth L P A H g⟩
    ⟨complexFibreLineL2Embedding C σ hSmooth L P A H s,
      complexFibreLineL2Embedding_mem_dbarDomain C σ hSmooth L P A H s⟩
  change inner ℂ
    (T.adjoint ⟨complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H g,
      complexFibreIntegratedAdjointGraphInput_mem_domain C σ hSmooth L P A H g⟩)
    (complexFibreLineL2Embedding C σ hSmooth L P A H s) =
    inner ℂ (complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H g)
      (T ⟨complexFibreLineL2Embedding C σ hSmooth L P A H s,
        complexFibreLineL2Embedding_mem_dbarDomain C σ hSmooth L P A H s⟩) at h
  dsimp only [T] at h
  rw [complexFibreIntegratedAdjointGraphDerivative_eq,
    complexFibreIntegratedDbarOperator_onSmooth] at h
  have hs := congrArg (starRingEnd ℂ)
    (complexFibreAdjointScalarCutoff_pairing C σ hSmooth L P A H i t
      (complexFibreIntegratedAdjointGraphDerivative C σ hSmooth L P A H g))
  have hf := congrArg (starRingEnd ℂ)
    (complexFibreAdjointFormCutoff_pairing C σ hSmooth L P H i t
      (complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H g))
  simp only [map_add, inner_conj_symm] at hs hf
  change inner ℂ (complexFibreIntegratedAdjointGraphDerivative C σ hSmooth L P A H g)
    (complexFibreLineL2Embedding C σ hSmooth L P A H s) = _ at hs
  change inner ℂ (complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H g)
    (complexFibreLineL2SmoothDbar C σ hSmooth L P H A s) = _ at hf
  rw [hs, hf] at h
  change inner ℂ
    (complexFibreFormL2AdjointCutoffError C σ hSmooth L P H i
        (complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H g) -
      complexFibreAdjointScalarCutoff C σ hSmooth L P A H i
        (complexFibreIntegratedAdjointGraphDerivative C σ hSmooth L P A H g))
      (chartTestL2 t) = _
  have hn : chartTestL2 (-(chartDbar ⊤ t)) = -chartTestL2 (chartDbar ⊤ t) :=
    (chartTestL2Linear ⊤).map_neg (chartDbar ⊤ t)
  rw [inner_sub_left, hn, inner_neg_right, h]
  abel

/-- Conjugation transports the actual weak equation into the accepted chart
dbar graph. The compact support is that of the original partition cutoff. -/
theorem complexFibreIntegratedAdjointGraph_local_closedGraph (i : P.frames)
    (g : complexFibreIntegratedAdjointGraph C σ hSmooth L P A H) :
    (chartL2Conj (complexFibreFormL2MetricCutoff C σ hSmooth L P H i
        (complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H g)),
      chartL2Conj (complexFibreIntegratedAdjointLocalDerivative C σ hSmooth L P A H i g)) ∈
      chartDbarClosedGraph :=
  chartDpartial_conjugate_closedGraph_of_weak_compactSupport
    (complexFibrePartitionChartCompact_isCompact C σ hSmooth L P i)
    (complexFibreFormL2MetricCutoff_support C σ hSmooth L P H i _)
    (complexFibreIntegratedAdjointGraph_hasWeakDpartial C σ hSmooth L P A H i g)

end ArithCoh.Archimedean
