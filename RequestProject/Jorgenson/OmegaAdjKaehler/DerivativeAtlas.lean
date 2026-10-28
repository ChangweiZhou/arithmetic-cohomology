import RequestProject.Jorgenson.OmegaAdjKaehler.AtlasExistence
import RequestProject.Jorgenson.OmegaAdjKaehler.AtlasTransition

/-! Unconditional chart-level adjunction for the actual original omegaAdj,
base changed to the smooth complex fibre. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.RelativeCanonical ArithCoh.Curves ArithCoh.Archimedean
open ArithCoh.Jorgenson.DeligneDualLine
namespace ArithCoh.Jorgenson.OmegaAdjKaehler
variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K)
  (σ : K →+* ℂ) (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))

/-- Genuine derivative frames of the original adjunction line on every
complex point, with exact analytic derivative transitions. -/
def omegaAdjDerivativeFrameAtlas :
    DerivativeFrameAtlas C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) := by
  let D := fun c => Classical.choice (nonempty_adjunctionChart C σ hSmooth c)
  exact {
    dom := fun c => AdjunctionChart.dom (D c)
    frame := fun c => AdjunctionChart.frame (D c)
    mem := fun c => AdjunctionChart.mem_dom (D c)
    transition := fun c c' p h h' hs hs' =>
      AdjunctionChart.frame_transition_value (D c) (D c') p h h' hs hs'
  }

end ArithCoh.Jorgenson.OmegaAdjKaehler
