import FaltingsRRActualGlobalIso
import FaltingsRRActualPointCoordinateRefinement
import FaltingsRRActualResiduePointGreenCore

/-! The original Green-residue omega point metric through the genuine
omegaAdjKaehlerIso,at the ACTUAL horizontal support. No free rho/weight or
comparison is supplied. Principal refinement is compared by the SAME actual
point-coordinate map,not by an assumed metric isometry. Immediate consumer:
actual omega/Cartier tensor metric → native residue Gram/arithmetic degree. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor ArithCoh.Archimedean
open ArithCoh.Jorgenson.DeligneDualLine ArithCoh.Jorgenson.OmegaAdjKaehler
namespace ArithCoh.Faltings.RiemannRochConstruction.OriginalOmegaPointMetric
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (i : actualHorizontalResidueSupportIndex C E σ)
local instance originalOmegaPointTopology : TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
local notation "X" => complexFibre C.toProjectiveFlatRelativeCurve σ
local notation "f" => complexFibreMap C.toProjectiveFlatRelativeCurve σ
local notation "p" => actualHorizontalResidueSupportPoint C E σ i
local notation "T" => cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth p
local notation "Q" => cotangentFrame C.toProjectiveFlatRelativeCurve σ hSmooth p
local notation "F" => complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)

/-- Actual cotangent coordinate at the genuine support point,on its fixed
original frame domain. -/
def actualCotangentPointCoordinate : GeometricComplexPointFibre (f).kaehler (p).val ≃ₗ[ℂ] ℂ :=
  let q := complexRationalPointLift C.toProjectiveFlatRelativeCurve σ T p
    (cotangentFrameDom_mem C.toProjectiveFlatRelativeCurve σ hSmooth p)
  let hq : q.val ≫ (T).ι = (p).val := congrArg Subtype.val
    (complexRationalPointLift_inclusion C.toProjectiveFlatRelativeCurve σ T p
      (cotangentFrameDom_mem C.toProjectiveFlatRelativeCurve σ hSmooth p))
  ArithCoh.Faltings.RootCoordinateRefinement.actualPointCoordinates (f).kaehler (p).val T q.val hq Q

/-- SAME actual global omegaAdj map followed by that actual cotangent
point coordinate. The source is the original complex-line point fibre. -/
def actualOmegaPointCoordinate : GeometricComplexPointFibre F (p).val ≃ₗ[ℂ] ℂ :=
  (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
    ((Scheme.Modules.pullback (p).val).mapIso (omegaAdjKaehlerIso C σ hSmooth))).toLinearEquiv).trans
      (actualCotangentPointCoordinate C E σ hSmooth i)

/-- EVERY principal refinement gives literally the SAME cotangent point
coordinate on EVERY genuine vector;no coordinate-comparison premise. -/
theorem actualCotangentPointCoordinate_refinement
    (U : (X).Opens) (hUT : U ≤ T)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hpU : pU ≫ U.ι = (p).val)
    (hrU : Set.range (p).val ⊆ (U : Set X)) :
    ArithCoh.Faltings.RootCoordinateRefinement.actualPointCoordinates (f).kaehler (p).val U pU hpU ((Q).mono hUT) =
      actualCotangentPointCoordinate C E σ hSmooth i := by
  unfold actualCotangentPointCoordinate
  exact ArithCoh.Faltings.RootCoordinateRefinement.actualPointCoordinates_refinement
    (f).kaehler (p).val T U hUT pU hpU _ _ hrU Q

variable
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))

/-- The exponent is the ORIGINAL constructed Green regular part at the
ACTUAL support point,with its already fixed sign. -/
def originalOmegaGreenLogCoefficient : ℝ :=
  -((complexFibreLogRegularPart C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected p).val p).re

/-- Actual original omega point metric through SAME global e. No model
weight,Jacobian,derivation or isometry is supplied. -/
def actualOriginalOmegaPointCore : InnerProductSpace.Core ℂ (GeometricComplexPointFibre F (p).val) :=
  geometricFibreWeightedHermitianCore F (p).val (actualOmegaPointCoordinate C E σ hSmooth i)
    (Real.exp (originalOmegaGreenLogCoefficient C E σ hSmooth i P A hConnected)) (Real.exp_pos _)

/-- Whole actual omega point norm,using the SAME global e and ORIGINAL
Green regular part. It is the actual omega factor of tensor cancellation. -/
theorem actualOriginalOmegaPointCore_norm (v : GeometricComplexPointFibre F (p).val) :
    letI := actualOriginalOmegaPointCore C E σ hSmooth i P A hConnected
    letI : NormedAddCommGroup (GeometricComplexPointFibre F (p).val) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    ‖v‖ = ‖actualOmegaPointCoordinate C E σ hSmooth i v‖ *
      Real.exp (((complexFibreLogRegularPart C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected p).val p).re) := by
  rw [actualOriginalOmegaPointCore,geometricFibreWeightedHermitianCore_norm,
    originalOmegaGreenLogCoefficient,Real.exp_neg,div_inv_eq_mul]

/-- The WHOLE original Green omega Hermitian core is unchanged on every
principal refinement of the SAME actual cotangent frame. This is actual
metric equality,not just equality on a selected unit. -/
theorem actualOriginalOmegaPointCore_refinement
    (U : (X).Opens) (hUT : U ≤ T)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hpU : pU ≫ U.ι = (p).val)
    (hrU : Set.range (p).val ⊆ (U : Set X)) :
    geometricFibreWeightedHermitianCore F (p).val
      ((((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
        ((Scheme.Modules.pullback (p).val).mapIso (omegaAdjKaehlerIso C σ hSmooth))).toLinearEquiv).trans
        (ArithCoh.Faltings.RootCoordinateRefinement.actualPointCoordinates (f).kaehler
          (p).val U pU hpU ((Q).mono hUT)))
      (Real.exp (originalOmegaGreenLogCoefficient C E σ hSmooth i P A hConnected))
      (Real.exp_pos _) = actualOriginalOmegaPointCore C E σ hSmooth i P A hConnected := by
  rw [actualCotangentPointCoordinate_refinement C E σ hSmooth i U hUT pU hpU hrU]
  rfl
end ArithCoh.Faltings.RiemannRochConstruction.OriginalOmegaPointMetric
