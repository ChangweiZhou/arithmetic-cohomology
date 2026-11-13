module

public import RequestProject.Archimedean.ThetaFamily.AbelPeriodMap

/-! Continuity of the actual Abel map is derived from its scalar-holomorphic
local lifts in the finite-dimensional intrinsic-energy continuous dual. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Module Submodule
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O
local instance abelPeriodMapContinuityPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
variable [ConnectedSpace (ComplexRationalPoint C σ)]

/-- The checked local lift is continuous in the actual energy-dual norm. -/
theorem anchoredLocalAbelLift_normed_continuous (p : ComplexRationalPoint C σ)
    (D : AbelChartDisk C σ hSmooth) :
    Continuous (fun q : D.domain C σ hSmooth =>
      abelDualToNormedEquiv C σ hSmooth (anchoredLocalAbelLift C σ hSmooth p D q)) := by
  apply continuous_clm_apply.mpr
  intro ω
  let ω' := (complexFibreHolomorphicOneFormEnergySectionOfForms C σ hSmooth
    (complexFibreCanonicalUnitPartition C σ hSmooth)).symm ω
  have hP := (holomorphicFormLocalPrimitive_analyticOnNhd C σ hSmooth ω' D.chart
    D.subordinate).continuousOn
  have hc : ContinuousOn (fun q =>
      abelPathIntegral C σ hSmooth (D.basePath C σ hSmooth p) ω' +
        (holomorphicFormLocalPrimitive C σ hSmooth ω' D.chart D.center ((φ D.chart) q) -
         holomorphicFormLocalPrimitive C σ hSmooth ω' D.chart D.center
           ((φ D.chart) (D.centerPoint C σ hSmooth)))) (D.domain C σ hSmooth) :=
    continuousOn_const.add
      ((hP.comp ((φ D.chart).continuousOn.mono inter_subset_left)
        (fun _ h => h.2)).sub continuousOn_const)
  exact continuousOn_iff_continuous_restrict.mp hc

/-- The global map into the actual compact Hausdorff quotient is continuous. -/
theorem abelPeriodMap_continuous (p : ComplexRationalPoint C σ) :
    Continuous (abelPeriodMap C σ hSmooth p) := by
  rw [continuous_iff_continuousAt]
  intro q
  obtain ⟨D, hq⟩ := exists_abelChartDisk_at C σ hSmooth q
  have hc : Continuous (fun x : D.domain C σ hSmooth =>
      abelPeriodMap C σ hSmooth p x.val) := by
    have he : (fun x : D.domain C σ hSmooth => abelPeriodMap C σ hSmooth p x.val) =
        (fun x : D.domain C σ hSmooth => abelPeriodProjection C σ hSmooth p
          (abelDualToNormedEquiv C σ hSmooth (anchoredLocalAbelLift C σ hSmooth p D x))) :=
      funext (abelPeriodMap_eq_anchoredLocalLift C σ hSmooth p D)
    rw [he]
    exact (abelPeriodProjection_continuous C σ hSmooth p).comp
      (anchoredLocalAbelLift_normed_continuous C σ hSmooth p D)
  exact (continuousOn_iff_continuous_restrict.mpr hc).continuousAt
    ((D.isOpen_domain C σ hSmooth).mem_nhds hq)

end ArithCoh.Archimedean.ThetaFamily
