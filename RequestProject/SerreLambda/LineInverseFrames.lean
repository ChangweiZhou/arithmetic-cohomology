module

public import RequestProject.RelativeCanonical.TensorLocalFramesCore
public import RequestProject.ProjectiveTwists.FiniteChartTrivial
public import RequestProject.RelativeCanonical.TensorLocalFrames

/-! The inverse of an actual framed line sheaf, with a genuine tensor evaluation
isomorphism. Its transition is the reverse original line transition, so it is
fixed by the original local frames rather than by any Ext coordinates. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical ArithCoh.Curves ArithCoh.Geom

variable {X : Scheme.{0}} {L : X.Modules} {ι : Type}
  (U : ι → X.Opens) (A : ∀ i, ModuleTrivialOn L (U i))

/-- The actual inverse line transition is the reverse coordinate change. -/
def inverseLineFrameCocycle : ChartCocycle U where
  transition i j := lineTransition (A j) (A i) (U i ⊓ U j) inf_le_right inf_le_left
  identity i W h := by
    rw [lineTransition_res]
    exact LinearEquiv.apply_symm_apply _ _
  composition i j k W hi hj hk := by
    rw [lineTransition_res, lineTransition_res, lineTransition_res, mul_comm]
    exact (lineTransition_apply (A k) (A j) W hk hj (((A i).e W hi).symm 1)).symm

/-- The original and reverse frame transitions are actual multiplicative inverses. -/
theorem lineFrameCocycle_inverse_transition (i j : ι) :
    (lineFrameCocycle U A).transition i j *
      (inverseLineFrameCocycle U A).transition i j = 1 := by
  have h := lineTransition_apply (A i) (A j) (U i ⊓ U j)
    inf_le_left inf_le_right (((A i).e (U i ⊓ U j) inf_le_left).symm 1)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- The genuine line sheaf glued from the inverse of the original frame cocycle. -/
def lineInverseOfFrames : X.Modules := chartModule U (inverseLineFrameCocycle U A)

/-- Tensor evaluation is an actual sheaf isomorphism, obtained from the original
line representation and the independently constructed inverse transition. -/
def lineInverseEvaluationIso (hU : (⨆ i, U i) = ⊤) :
    sheafTensor L (lineInverseOfFrames U A) ≅ SheafOfModules.unit X.ringCatSheaf :=
  sheafTensorIso (lineFrameIso U A hU).symm (Iso.refl _) ≪≫
    chartTensorIso (g := lineFrameCocycle U A) (g' := inverseLineFrameCocycle U A)
      (g'' := chartCocycleOne U)
      (fun i j => (lineFrameCocycle_inverse_transition U A i j).symm) hU ≪≫
    chartOneIso U (chartCocycleOne U) (fun _ _ => rfl) hU

/-- The constructed inverse has its genuine canonical chart frames. -/
theorem lineInverseOfFrames_locallyRankOne (hU : (⨆ i, U i) = ⊤) :
    LocallyRankOne (lineInverseOfFrames U A) :=
  chartModule_locallyRankOne (inverseLineFrameCocycle U A) hU

/-- Its local coordinate change is exactly the original reverse transition. -/
theorem lineInverseOfFrames_transition (i j : ι) (W : X.Opens)
    (hi : W ≤ U i) (hj : W ≤ U j)
    (s : Γ(lineInverseOfFrames U A, W)) :
    chartSections (inverseLineFrameCocycle U A) i hi s =
      lineTransition (A j) (A i) W hj hi *
        chartSections (inverseLineFrameCocycle U A) j hj s := by
  have h := chartSections_transition (inverseLineFrameCocycle U A) i j (le_inf hi hj) s
  simpa only [inverseLineFrameCocycle, lineTransition_res] using h

end ArithCoh.SerreLambda
