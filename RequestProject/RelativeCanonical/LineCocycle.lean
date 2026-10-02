module
public import RequestProject.RelativeCanonical.LineCoordinates
public import RequestProject.ProjectiveTwists.FiniteChartGluing

/-! Transition cocycle of an actual line sheaf with genuine local frames. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace ArithCoh.RelativeCanonical
open ArithCoh.Curves ArithCoh.Geom
variable {X : Scheme.{0}} {F : X.Modules} {ι : Type}
  (U : ι → X.Opens) (A : ∀ i, ModuleTrivialOn F (U i))

/-- Scalar transitions come from the given sheaf itself. -/
def lineFrameCocycle : ChartCocycle U where
  transition i j := lineTransition (A i) (A j) (U i ⊓ U j) inf_le_left inf_le_right
  identity i W h := by
    rw [lineTransition_res]
    exact LinearEquiv.apply_symm_apply _ _
  composition i j k W hi hj hk := by
    rw [lineTransition_res, lineTransition_res, lineTransition_res]
    exact (lineTransition_apply (A i) (A j) W hi hj (((A k).e W hk).symm 1)).symm

end ArithCoh.RelativeCanonical
