module

/- Private bounded import/prefix compatibility cut of exact revision 868295142f2171d99ca747acc42b32e15d655e9b. Existing declaration bodies are unchanged. SOURCE ONLY until a source-bound receipt records acceptance. -/

public import RequestProject.RelativeCanonical.ModuleLineCoordinatesCore

/-! Exact original inverse cocycle and tautological unit frames. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.RelativeCanonical ArithCoh.Geom ArithCoh.Curves
namespace ArithCoh.DRR.Divisor

section Cocycles

variable {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens}

/-- **The inverse cocycle** `g⁻¹_{ij} = g_{ji}`. -/
def cocycleInv (g : ChartCocycle U) : ChartCocycle U where
  transition i j := resO (le_of_eq (inf_comm (U i) (U j))) (g.transition j i)
  identity i W h := by
    rw [resO_resO]
    exact g.identity i W h
  composition i j k W hi hj hk := by
    rw [resO_resO, resO_resO, resO_resO, mul_comm]
    exact g.composition k j i W hk hj hi

/-- `g_{ij} · g⁻¹_{ij} = 1`. -/
lemma cocycle_mul_inv_transition (g : ChartCocycle U) (i j : ι) :
    g.transition i j * (cocycleInv g).transition i j = 1 := by
  have h := g.composition i j i (U i ⊓ U j) inf_le_left inf_le_right inf_le_left
  rw [resO_refl, g.identity i (U i ⊓ U j) inf_le_left] at h
  rw [← h]
  rfl

/-- The tautological frame of `𝒪_X`. -/
def unitFrame (V : X.Opens) : ModuleTrivialOn (SheafOfModules.unit X.ringCatSheaf) V where
  e _ _ := LinearEquiv.refl _ _
  res _ _ _ _ _ := rfl

/-- The cocycle of the tautological frames is trivial. -/
lemma unitFrameCocycle_transition (i j : ι) :
    (lineFrameCocycle U (fun i => unitFrame (U i))).transition i j = 1 := rfl

end Cocycles

end ArithCoh.DRR.Divisor
