module

public import RequestProject.Archimedean.ComplexFibreGlobalChartTestLinePairing
public import RequestProject.Archimedean.ComplexFibreSupportedChartTestFormPairing
public import RequestProject.Archimedean.ComplexFibreIntegratedGlobalGraph

/-! New actual graph lift of compact receiving-chart tests, 2026-10-10.
The carrier is the published closure of the original smooth dbar graph.
Its norm is derived from the actual line/form pairings and is exactly the
AH-weighted coefficient energy plus the H-weighted derivative energy.
Fresh Lean validation is required; no graph membership is assumed. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology InnerProductSpace

namespace ArithCoh.Archimedean

private theorem integral_real_weight_star_mul (w : ℂ → ℝ) (f : ℂ → ℂ) :
    (∫ z : ℂ, (w z : ℂ) * star (f z) * f z) =
      ((∫ z : ℂ, w z * ‖f z‖ ^ 2 : ℝ) : ℂ) := by
  calc
    _ = ∫ z : ℂ, ((w z * ‖f z‖ ^ 2 : ℝ) : ℂ) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        change (w z : ℂ) * star (f z) * f z = ((w z * ‖f z‖ ^ 2 : ℝ) : ℂ)
        rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
        simp only [Complex.star_def, mul_assoc]
    _ = _ := integral_complex_ofReal

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance globalChartGraphLiftPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- Linear lifting into the genuine original closed graph. -/
def complexFibreGlobalChartGraphTest
    (j : ComplexFibreLineFrameChartIndex C σ L) :
    𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℂ) →ₗ[ℂ]
      complexFibreIntegratedGlobalGraph C σ hSmooth L P A H :=
  let T := (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm.toLinearMap.comp
    (complexFibreGlobalChartTestSection C σ hSmooth L j)
  ((complexFibreIntegratedGlobalGraphCoordinates C σ hSmooth L P A H).comp T).codRestrict
    (complexFibreIntegratedGlobalGraph C σ hSmooth L P A H) (fun u =>
      (LinearMap.range (complexFibreIntegratedGlobalGraphCoordinates C σ hSmooth L P A H)).le_topologicalClosure
        (LinearMap.mem_range_self _ (T u)))

theorem complexFibreGlobalChartGraphTest_input
    (j : ComplexFibreLineFrameChartIndex C σ L)
    (u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℂ)) :
    complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H
      (complexFibreGlobalChartGraphTest C σ hSmooth L P A H j u) =
      complexFibreLineL2Embedding C σ hSmooth L P A H
        ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm
          (complexFibreGlobalChartTestSection C σ hSmooth L j u)) := rfl

theorem complexFibreGlobalChartGraphTest_derivative
    (j : ComplexFibreLineFrameChartIndex C σ L)
    (u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℂ)) :
    complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
      (complexFibreGlobalChartGraphTest C σ hSmooth L P A H j u) =
      complexFibreSmoothFormToL2 C σ hSmooth L P H
        (complexFibreOpenLineDbar C σ hSmooth L ⊤
          (complexFibreGlobalChartTestSection C σ hSmooth L j u)) := by
  change complexFibreLineL2SmoothDbar C σ hSmooth L P H A
    ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm
      (complexFibreGlobalChartTestSection C σ hSmooth L j u)) = _
  simp only [complexFibreLineL2SmoothDbar, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]

/-- The exact graph energy on the original carrier, with its actual weights. -/
theorem complexFibreGlobalChartGraphTest_norm_sq
    (j : ComplexFibreLineFrameChartIndex C σ L)
    (u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℂ)) :
    ‖complexFibreGlobalChartGraphTest C σ hSmooth L P A H j u‖ ^ 2 =
      chartWeightedNormSq (fun z => A.weight j z * H.weight j z) u +
      chartWeightedNormSq (H.weight j) (chartDbar (complexFibreLineFrameTarget C σ hSmooth L j) u) := by
  rw [complexFibreIntegratedGlobalGraph_norm_sq,
    complexFibreGlobalChartGraphTest_input, complexFibreGlobalChartGraphTest_derivative]
  congr 1
  · rw [norm_sq_eq_re_inner (𝕜 := ℂ), complexFibreLineL2Embedding_inner]
    simp only [LinearEquiv.apply_symm_apply]
    rw [complexFibreIntegratedLinePairing_supportedChartTest]
    simp_rw [complexFibreOriginalLineCoefficient_supportedChartTest_self]
    rw [integral_real_weight_star_mul]
    rfl
  · rw [norm_sq_eq_re_inner (𝕜 := ℂ), complexFibreSmoothFormToL2_inner,
      complexFibreIntegratedFormPairing_globalChartTestSection_dbar]
    simp_rw [complexFibreOriginalLineDbarCoefficient_globalChartTest_self]
    rw [integral_real_weight_star_mul]
    rfl

end ArithCoh.Archimedean
