module

public import RequestProject.RelativeCanonical.ModuleLineCoordinatesCore
public import RequestProject.RelativeCanonical.LocalIsomorphismCore
public import RequestProject.TwistGeneration.ChartMapCore

/-! The original sheaf line is represented by its actual local-frame cocycle.
Both the map and proof of isomorphism are the exact original bodies. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.RelativeCanonical
open ArithCoh.Curves ArithCoh.Geom
variable {X : Scheme.{0}} {F : X.Modules} {ι : Type}
  (U : ι → X.Opens) (A : ∀ i, ModuleTrivialOn F (U i))

def lineFrameGenerator (i : ι) : Γ(F,U i) := ((A i).e (U i) le_rfl).symm 1

lemma lineFrameGenerator_compatible (i j : ι) :
    (lineFrameCocycle U A).transition i j •
      moduleRes F inf_le_left (lineFrameGenerator U A i) =
      moduleRes F inf_le_right (lineFrameGenerator U A j) := by
  apply ((A i).e (U i ⊓ U j) inf_le_left).injective
  simp only [map_smul]
  change _ • (A i).e _ _ (F.presheaf.map _ _) = _
  rw [(A i).res (U i) (U i ⊓ U j) le_rfl inf_le_left]
  simp only [lineFrameGenerator, LinearEquiv.apply_symm_apply, map_one, smul_eq_mul, mul_one]
  change lineTransition (A i) (A j) _ _ _ = _
  rw [ModuleTrivialOn.symm_res (A j) (U j) (U i ⊓ U j) le_rfl inf_le_right, map_one]
  rfl

/-- The actual morphism obtained by gluing the genuine local generators. -/
def lineFrameMap (hU : (⨆ i, U i) = ⊤) : chartModule U (lineFrameCocycle U A) ⟶ F :=
  chartMap U (lineFrameCocycle U A) F hU (lineFrameGenerator U A)
    (lineFrameGenerator_compatible U A)

lemma lineFrameMap_coordinates (hU : (⨆ i, U i) = ⊤) (i : ι)
    (W : X.Opens) (hW : W ≤ U i) (s : ChartSec U (lineFrameCocycle U A) W) :
    (A i).e W hW ((lineFrameMap U A hU).app W s) =
      chartSections (lineFrameCocycle U A) i hW s := by
  rw [lineFrameMap, chartMap_app_on_chart U (lineFrameCocycle U A) F hU
    (lineFrameGenerator U A) (lineFrameGenerator_compatible U A) i hW s, map_smul]
  change _ • (A i).e W hW (F.presheaf.map _ _) = _
  rw [(A i).res (U i) W le_rfl hW]
  simp [lineFrameGenerator]

/-- This representation is an isomorphism of the genuine module sheaves. -/
def lineFrameIso (hU : (⨆ i, U i) = ⊤) : chartModule U (lineFrameCocycle U A) ≅ F := by
  haveI := sheafMap_isIso_of_cover U hU (lineFrameMap U A hU) (by
    intro i W hW
    let e := (chartSections (lineFrameCocycle U A) i hW).trans ((A i).e W hW).symm
    have he : (lineFrameMap U A hU).val.app (op W) = e.toModuleIso.hom := by
      apply ModuleCat.hom_ext
      ext s
      apply ((A i).e W hW).injective
      change (A i).e W hW ((lineFrameMap U A hU).app W s) =
        (A i).e W hW (((A i).e W hW).symm (chartSections (lineFrameCocycle U A) i hW s))
      rw [lineFrameMap_coordinates, LinearEquiv.apply_symm_apply]
    rw [he]
    exact e.bijective)
  exact asIso (lineFrameMap U A hU)
end ArithCoh.RelativeCanonical
