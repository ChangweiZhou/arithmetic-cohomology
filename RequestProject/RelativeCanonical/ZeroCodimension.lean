module
public import RequestProject.RelativeCanonical.DeterminantCocycle
public import RequestProject.ProjectiveTwists.FiniteChartTrivial
public import RequestProject.RelativeCanonical.SheafTensor

/-! The determinant normalization in codimension zero is canonical: the empty
matrix has determinant one, so adjunction reduces to the ambient line. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace ArithCoh.RelativeCanonical
open ArithCoh.Geom
variable {X : Scheme.{0}} {F : X.Modules} {ι : Type}
  (U : ι → X.Opens) (A : ∀ i, ModuleRankFrameOn F (U i) 0)

def zeroConormalDeterminantIso (hU : (⨆ i,U i) = ⊤) :
    determinantLine U A ≅ SheafOfModules.unit X.ringCatSheaf :=
  chartOneIso U (determinantCocycle U A)
    (fun i j => Matrix.det_isEmpty) hU

def zeroNormalDeterminantIso (hU : (⨆ i,U i) = ⊤) :
    normalDeterminantLine U A ≅ SheafOfModules.unit X.ringCatSheaf :=
  chartOneIso U (normalDeterminantCocycle U A)
    (fun i j => Matrix.det_isEmpty) hU

/-- Actual sheaf-level adjunction normalization for a supplied zero-rank conormal frame. -/
def zeroCodimensionAdjunctionIso (hU : (⨆ i,U i) = ⊤) (W : X.Modules) :
    sheafTensor (normalDeterminantLine U A) W ≅ W :=
  sheafTensorIso (zeroNormalDeterminantIso U A hU) (Iso.refl W) ≪≫
    sheafTensorLeftUnitIso W
end ArithCoh.RelativeCanonical
