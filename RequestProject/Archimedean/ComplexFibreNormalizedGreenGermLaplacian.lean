module

public import RequestProject.Archimedean.ComplexFibreSmoothScalarLaplacianGerm
public import RequestProject.Archimedean.ComplexFibreGreenOffPoleRegularity

/-!
# The actual off-pole equation needed for Green reciprocity

Every original globally smooth representative of a non-pole germ of the
constructed potential has Faltings action exactly minus inverse total area.
The chart-cutoff Hessian trace and the already constructed correction establish
this equation. The statement assumes neither a weak-to-classical principle nor
a differential equation for the kernel.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter
open ArithCoh.Curves
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance normalizedGreenGermPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance normalizedGreenGermPointMeasurable :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance normalizedGreenGermPointBorel :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-- An actual smooth germ of the singular cutoff has the literal smooth residual
as its action away from the original pole, including chart-boundary points. -/
theorem complexFibreGlobalCutoffNegLog_smooth_germ_laplacian
    (q x : ComplexRationalPoint C σ) (hxq : x ≠ q)
    (s : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hs : complexFibreGlobalCutoffNegLog C σ hSmooth q =ᶠ[𝓝 x] s.val) :
    ((complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) s).val x = (complexFibreCanonicalLogAreaResidual C σ hSmooth A q).val x := by
  let i := complexFibreCanonicalUnitFrameChart C σ q
  let φ := complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i
  let Ω := complexFibreLineFrameTarget C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i
  let a := φ q
  have hq : q ∈ φ.source := complexFibreLineFrameChart_mem_source C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i
  have ha : a ∈ Ω := φ.map_source hq
  by_cases hx : x ∈ φ.source
  · have hz : φ x ∈ φ.target := φ.map_source hx
    have hza : φ x ≠ a := fun h => hxq (φ.injOn hx hq h)
    have hc : Tendsto φ.symm (𝓝 (φ x)) (𝓝 x) := by
      simpa only [φ.left_inv hx] using (φ.symm.continuousAt hz).tendsto
    have hsg : complexFibreScalarInChart C σ hSmooth s.val q =ᶠ[𝓝 (φ x)]
        chartCutoffNegLogPotential Ω a ha := by
      filter_upwards [φ.open_target.mem_nhds hz, hs.symm.comp_tendsto hc] with z hz' hsz
      change s.val (φ.symm z) = chartCutoffNegLogPotential Ω a ha z
      change s.val (φ.symm z) = complexFibreGlobalCutoffNegLog C σ hSmooth q (φ.symm z) at hsz
      rw [hsz, complexFibreGlobalCutoffNegLog_apply C σ hSmooth q
        (φ.symm z) (φ.map_target hz'), φ.right_inv hz']
      rfl
    have hL := complexFibreSmoothScalarFaltingsLaplacian_in_chart
      C σ hSmooth A s i (φ x) hz
    change ((complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) s).val (φ.symm (φ x)) = _ at hL
    have hic : i.center = q := rfl
    rw [hic] at hL
    rw [φ.left_inv hx, chartClassical_laplacian_congr hsg,
      chartCutoffNegLogPotential_classical_laplacian Ω a ha hza] at hL
    have hR := complexFibreCanonicalLogAreaResidual_in_chart C σ hSmooth A q (φ x) hz
    change (complexFibreCanonicalLogAreaResidual C σ hSmooth A q).val
      (φ.symm (φ x)) = _ at hR
    rw [φ.left_inv hx] at hR
    rw [hL, hR]
    simp only [mul_inv_rev]
    ring
  · have hzero : complexFibreGlobalCutoffNegLog C σ hSmooth q =ᶠ[𝓝 x] 0 :=
      complexFibreGlobalCutoffNegLog_eventuallyEq_zero_off_compact C σ hSmooth q x
        (fun h => hx (complexFibreCutoffNegLogCompact_subset_source C σ hSmooth q h))
    have hLzero : ((complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) s).val x = 0 := by
      have h := complexFibreSmoothScalarFaltingsLaplacian_congr_germ C σ hSmooth A s
        (complexFibreSmoothScalarConstant C σ hSmooth 0) x (hs.symm.trans hzero)
      rw [complexFibreSmoothScalarFaltingsLaplacian_constant] at h
      exact h
    have hRzero : (complexFibreCanonicalLogAreaResidual C σ hSmooth A q).val x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx
        (complexFibreCanonicalLogAreaResidual_tsupport_subset_source C σ hSmooth A q h))
    exact hLzero.trans hRzero.symm

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
local notation "μ" => complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A
local notation "V" => Measure.real (complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) univ

/-- The literal normalized fixed-pole potential has the actual constant action
on every original smooth non-pole germ. This is the sole classical PDE input to
the disjoint-cutoff reciprocity argument. -/
theorem complexFibreNormalizedLogPotential_smooth_germ_laplacian
    (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
    (q x : ComplexRationalPoint C σ) (hxq : x ≠ q)
    (s : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hs : complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q =ᶠ[𝓝 x] s.val) :
    ((complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) s).val x = -((V⁻¹ : ℝ) : ℂ) := by
  obtain ⟨t, ht⟩ := complexFibreGlobalCutoffNegLog_exists_smooth_germ C σ hSmooth q x hxq
  let r := complexFibreLogRegularPart C σ hSmooth P A hConnected q
  have hsr : s.val =ᶠ[𝓝 x] (t + r).val := by
    filter_upwards [hs, ht] with y hsy hty
    change s.val y = t.val y + r.val y
    rw [← hsy]
    change complexFibreGlobalCutoffNegLog C σ hSmooth q y + r.val y = _
    rw [hty]
  have hr : (complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) r = complexFibreCanonicalLogMeanZeroForcing C σ hSmooth P A q := by
    rw [show r = complexFibreChosenLogSmoothCorrection C σ hSmooth P A hConnected q -
      complexFibreSmoothScalarConstant C σ hSmooth
        (complexFibreCutoffNegLogMean C σ hSmooth P A q) from rfl,
      complexFibreSmoothScalarFaltingsLaplacian_sub_constant,
      complexFibreChosenLogSmoothCorrection_laplacian]
  rw [complexFibreSmoothScalarFaltingsLaplacian_congr_germ C σ hSmooth A s (t + r) x hsr,
    complexFibreSmoothScalarFaltingsLaplacian_add, hr]
  change ((complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) t).val x + (complexFibreCanonicalLogMeanZeroForcing C σ hSmooth P A q).val x = _
  rw [complexFibreGlobalCutoffNegLog_smooth_germ_laplacian C σ hSmooth A q x hxq t ht,
    complexFibreCanonicalLogMeanZeroForcing_apply]
  ring

end ArithCoh.Archimedean
