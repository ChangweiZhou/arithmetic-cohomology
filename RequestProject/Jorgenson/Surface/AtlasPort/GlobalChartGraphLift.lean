module

public import RequestProject.Jorgenson.Surface.AtlasPort.GlobalChartTestLinePairing
public import RequestProject.Jorgenson.Surface.AtlasPort.SupportedChartTestFormPairing
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedGlobalGraph

/-! New actual graph lift of compact receiving-chart tests, 2026-10-10.
The carrier is the published closure of the original smooth dbar graph.
Its norm is derived from the actual line/form pairings and is exactly the
AH-weighted coefficient energy plus the H-weighted derivative energy.
Fresh Lean validation is required; no graph membership is assumed. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped ContDiff Distributions Topology InnerProductSpace

namespace ArithCoh.Archimedean.AtlasPort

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

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

/-- Linear lifting into the genuine original closed graph. -/
def complexFibreGlobalChartGraphTest
    (j : 𝔛.ι) :
    𝓓(complexFibreLineFrameTarget 𝔛 j, ℂ) →ₗ[ℂ]
      complexFibreIntegratedGlobalGraph 𝔛 P A H :=
  let T := (complexFibreLineEnergySectionEquiv 𝔛 P A H).symm.toLinearMap.comp
    (complexFibreGlobalChartTestSection 𝔛 j)
  ((complexFibreIntegratedGlobalGraphCoordinates 𝔛 P A H).comp T).codRestrict
    (complexFibreIntegratedGlobalGraph 𝔛 P A H) (fun u =>
      (LinearMap.range (complexFibreIntegratedGlobalGraphCoordinates 𝔛 P A H)).le_topologicalClosure
        (LinearMap.mem_range_self _ (T u)))

theorem complexFibreGlobalChartGraphTest_input
    (j : 𝔛.ι)
    (u : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℂ)) :
    complexFibreIntegratedGlobalGraphInput 𝔛 P A H
      (complexFibreGlobalChartGraphTest 𝔛 P A H j u) =
      complexFibreLineL2Embedding 𝔛 P A H
        ((complexFibreLineEnergySectionEquiv 𝔛 P A H).symm
          (complexFibreGlobalChartTestSection 𝔛 j u)) := rfl

theorem complexFibreGlobalChartGraphTest_derivative
    (j : 𝔛.ι)
    (u : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℂ)) :
    complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H
      (complexFibreGlobalChartGraphTest 𝔛 P A H j u) =
      complexFibreSmoothFormToL2 𝔛 P H
        (complexFibreOpenLineDbar 𝔛 ⊤
          (complexFibreGlobalChartTestSection 𝔛 j u)) := by
  change complexFibreLineL2SmoothDbar 𝔛 P H A
    ((complexFibreLineEnergySectionEquiv 𝔛 P A H).symm
      (complexFibreGlobalChartTestSection 𝔛 j u)) = _
  simp only [complexFibreLineL2SmoothDbar, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]

/-- The exact graph energy on the original carrier, with its actual weights. -/
theorem complexFibreGlobalChartGraphTest_norm_sq
    (j : 𝔛.ι)
    (u : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℂ)) :
    ‖complexFibreGlobalChartGraphTest 𝔛 P A H j u‖ ^ 2 =
      chartWeightedNormSq (fun z => A.weight j z * H.weight j z) u +
      chartWeightedNormSq (H.weight j) (chartDbar (complexFibreLineFrameTarget 𝔛 j) u) := by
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

end ArithCoh.Archimedean.AtlasPort