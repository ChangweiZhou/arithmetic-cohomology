module

public import RequestProject.Archimedean.ThetaFamily.AbelPeriodMapContinuity
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! The actual scalar integral primitives form an analytic map into the
intrinsic-energy continuous dual. The anchored lift is exactly the local
representative already used by the global Abel map. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Metric
open ArithCoh.Curves
open scoped ContDiff

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O
local notation "Energy" => ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth
  (complexFibreCanonicalUnitPartition C σ hSmooth)
local instance abelLocalNormedPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The actual dual-valued primitive, extended by zero only outside its disk. -/
def localAbelNormedLift (D : AbelChartDisk C σ hSmooth) (z : ℂ) :
    AbelNormedPeriodSpace C σ hSmooth := by
  classical
  exact if hz : z ∈ ball D.center D.radius then
    abelDualToNormedEquiv C σ hSmooth
      (localAbelDualLift C σ hSmooth D.chart D.positive D.subordinate ⟨z, hz⟩)
  else 0

theorem localAbelNormedLift_apply (D : AbelChartDisk C σ hSmooth)
    {z : ℂ} (hz : z ∈ ball D.center D.radius) (η : Energy) :
    localAbelNormedLift C σ hSmooth D z η =
      holomorphicFormLocalPrimitive C σ hSmooth
        ((complexFibreHolomorphicOneFormEnergySectionOfForms C σ hSmooth
          (complexFibreCanonicalUnitPartition C σ hSmooth)).symm η)
        D.chart D.center z := by
  simp only [localAbelNormedLift, dif_pos hz, abelDualToNormedEquiv_apply,
    localAbelDualLift_apply]

/-- Analytic regularity in the actual norm follows from all scalar evaluations. -/
theorem localAbelNormedLift_contDiffOn (D : AbelChartDisk C σ hSmooth) :
    ContDiffOn ℂ ω (localAbelNormedLift C σ hSmooth D) (ball D.center D.radius) := by
  apply contDiffOn_clm_apply.mpr
  intro η
  exact (holomorphicFormLocalPrimitive_analyticOnNhd C σ hSmooth
    ((complexFibreHolomorphicOneFormEnergySectionOfForms C σ hSmooth
      (complexFibreCanonicalUnitPartition C σ hSmooth)).symm η)
    D.chart D.subordinate).contDiffOn_of_completeSpace.congr
      (fun z hz => localAbelNormedLift_apply C σ hSmooth D hz η)

variable [ConnectedSpace (ComplexRationalPoint C σ)]

/-- The analytic local lift with the actual base-path offset. -/
def anchoredLocalAbelNormedLift (p : ComplexRationalPoint C σ)
    (D : AbelChartDisk C σ hSmooth) (z : ℂ) : AbelNormedPeriodSpace C σ hSmooth :=
  abelDualToNormedEquiv C σ hSmooth (abelPathIntegral C σ hSmooth
    (D.basePath C σ hSmooth p)) + localAbelNormedLift C σ hSmooth D z

theorem anchoredLocalAbelNormedLift_contDiffOn (p : ComplexRationalPoint C σ)
    (D : AbelChartDisk C σ hSmooth) :
    ContDiffOn ℂ ω (anchoredLocalAbelNormedLift C σ hSmooth p D)
      (ball D.center D.radius) :=
  contDiffOn_const.add (localAbelNormedLift_contDiffOn C σ hSmooth D)

/-- This is the same anchored lift as the checked path-integral representative. -/
theorem anchoredLocalAbelNormedLift_eq (p : ComplexRationalPoint C σ)
    (D : AbelChartDisk C σ hSmooth) (q : D.domain C σ hSmooth) :
    anchoredLocalAbelNormedLift C σ hSmooth p D ((φ D.chart) q.val) =
      abelDualToNormedEquiv C σ hSmooth (anchoredLocalAbelLift C σ hSmooth p D q) := by
  ext η
  rw [anchoredLocalAbelNormedLift, ContinuousLinearMap.add_apply,
    localAbelNormedLift_apply C σ hSmooth D q.property.2]
  simp only [abelDualToNormedEquiv_apply, anchoredLocalAbelLift,
    LinearMap.add_apply, localAbelChartIncrement, LinearMap.sub_apply,
    localAbelDualLift_apply, AbelChartDisk.centerPoint,
    (φ D.chart).right_inv (D.subordinate (mem_ball_self D.positive)),
    holomorphicFormLocalPrimitive_center, sub_zero]

end ArithCoh.Archimedean.ThetaFamily
