module
public import RequestProject.RelativeCanonical.DeterminantCocycleCore
public import RequestProject.RelativeCanonical.ChartTensorCore
public import RequestProject.ProjectiveTwists.FiniteChartTrivial

/-! Actual evaluation isomorphisms for determinant and inverse determinant lines. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace ArithCoh.RelativeCanonical
open ArithCoh.Geom
variable {X : Scheme.{0}} {F : X.Modules} {n : ℕ} {ι : Type}
  (U : ι → X.Opens) (A : ∀ i, ModuleRankFrameOn F (U i) n)

/-- Evaluation of the actual determinant line against its inverse is an
isomorphism of module sheaves, obtained from normalized chart multiplication. -/
def determinantEvaluationIso (hU : (⨆ i, U i) = ⊤) :
    sheafTensor (determinantLine U A) (normalDeterminantLine U A) ≅
      SheafOfModules.unit X.ringCatSheaf :=
  chartTensorIso (g := determinantCocycle U A) (g' := normalDeterminantCocycle U A)
    (g'' := chartCocycleOne U) (fun i j => (determinant_normal_transition U A i j).symm)
    hU ≪≫ chartOneIso U (chartCocycleOne U) (fun _ _ => rfl) hU

/-- The reversed evaluation has the same normalization. -/
def normalDeterminantEvaluationIso (hU : (⨆ i, U i) = ⊤) :
    sheafTensor (normalDeterminantLine U A) (determinantLine U A) ≅
      SheafOfModules.unit X.ringCatSheaf :=
  chartTensorIso (g := normalDeterminantCocycle U A) (g' := determinantCocycle U A)
    (g'' := chartCocycleOne U)
    (fun i j => by
      change 1 = _ * _
      rw [mul_comm]
      exact (determinant_normal_transition U A i j).symm)
    hU ≪≫ chartOneIso U (chartCocycleOne U) (fun _ _ => rfl) hU
end ArithCoh.RelativeCanonical
