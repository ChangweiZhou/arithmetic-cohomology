module

/- Private source-only exact degree-application cut. Not compiled. -/
public import RequestProject.DRR.Divisor.PositiveTwistCocycleCore
public import RequestProject.TwistGeneration.ChartMapCore


/-! The section-induced map from the genuine inverse frame-cocycle line to the
structure module. The local equation is the coordinate of the original section.
This first cut preserves that normalization; factorization through the native
zero ideal and its proof of isomorphism are separate geometric steps. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.Geom ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
namespace ArithCoh.TwistGeneration
variable {X : Scheme.{0}} (L : X.Modules) {ι : Type} (U : ι → X.Opens)
  (A : ∀ i, ModuleTrivialOn L (U i)) (s : Γ(L, ⊤))

/-- The literal coordinate of the original global section on a chosen frame. -/
def lineSectionFrameCoordinate (i : ι) : Γ(X, U i) :=
  (A i).e (U i) le_rfl (moduleRes L le_top s)

/-- Restriction preserves that same section coordinate on every subopen. -/
lemma lineSectionFrameCoordinate_res (i : ι) (W : X.Opens) (hW : W ≤ U i) :
    resO hW (lineSectionFrameCoordinate L U A s i) =
      (A i).e W hW (moduleRes L le_top s) := by
  rw [lineSectionFrameCoordinate, ← (A i).res (U i) W le_rfl hW]
  change (A i).e W hW (moduleRes L hW (moduleRes L le_top s)) = _
  rw [moduleRes_comp]

/-- Section coordinates transform by the inverse line cocycle, exactly as
needed for the actual morphism from the inverse line to the structure module. -/
lemma lineSectionFrameCoordinate_inverse_compatible (i j : ι) :
    (cocycleInv (lineFrameCocycle U A)).transition i j •
      moduleRes (SheafOfModules.unit X.ringCatSheaf) inf_le_left
        (lineSectionFrameCoordinate L U A s i) =
      moduleRes (SheafOfModules.unit X.ringCatSheaf) inf_le_right
        (lineSectionFrameCoordinate L U A s j) := by
  change (cocycleInv (lineFrameCocycle U A)).transition i j *
      resO inf_le_left (lineSectionFrameCoordinate L U A s i) =
    resO inf_le_right (lineSectionFrameCoordinate L U A s j)
  rw [lineSectionFrameCoordinate_res, lineSectionFrameCoordinate_res,
    lineTransition_apply (A i) (A j) (U i ⊓ U j) inf_le_left inf_le_right]
  change (cocycleInv (lineFrameCocycle U A)).transition i j *
      ((lineFrameCocycle U A).transition i j *
        (A j).e (U i ⊓ U j) inf_le_right (moduleRes L le_top s)) = _
  rw [← mul_assoc, mul_comm ((cocycleInv (lineFrameCocycle U A)).transition i j),
    cocycle_mul_inv_transition, one_mul]

/-- The actual section-induced morphism from the inverse frame-cocycle line. -/
def inverseLineSectionToUnit (hU : (⨆ i, U i) = ⊤) :
    chartModule U (cocycleInv (lineFrameCocycle U A)) ⟶
      SheafOfModules.unit X.ringCatSheaf :=
  chartMap U (cocycleInv (lineFrameCocycle U A))
    (SheafOfModules.unit X.ringCatSheaf) hU
    (lineSectionFrameCoordinate L U A s)
    (lineSectionFrameCoordinate_inverse_compatible L U A s)

/-- On every actual chart subopen this map is multiplication by the coordinate
of the original section, rather than an unspecified isomorphism of lines. -/
lemma inverseLineSectionToUnit_app (hU : (⨆ i, U i) = ⊤)
    (i : ι) (W : X.Opens) (hW : W ≤ U i)
    (t : ChartSec U (cocycleInv (lineFrameCocycle U A)) W) :
    (inverseLineSectionToUnit L U A s hU).app W t =
      chartSections (cocycleInv (lineFrameCocycle U A)) i hW t *
        (A i).e W hW (moduleRes L le_top s) := by
  rw [inverseLineSectionToUnit, chartMap_app_on_chart]
  change chartSections (cocycleInv (lineFrameCocycle U A)) i hW t *
      resO hW (lineSectionFrameCoordinate L U A s i) = _
  rw [lineSectionFrameCoordinate_res]

/-- The actual inverse local frame maps to the original local equation. -/
lemma inverseLineSectionToUnit_frame (hU : (⨆ i, U i) = ⊤) (i : ι) :
    (inverseLineSectionToUnit L U A s hU).app (U i)
      ((chartSections (cocycleInv (lineFrameCocycle U A)) i le_rfl).symm 1) =
      lineSectionFrameCoordinate L U A s i :=
  chartMap_app_frame U (cocycleInv (lineFrameCocycle U A))
    (SheafOfModules.unit X.ringCatSheaf) hU
    (lineSectionFrameCoordinate L U A s)
    (lineSectionFrameCoordinate_inverse_compatible L U A s) i

end ArithCoh.TwistGeneration
