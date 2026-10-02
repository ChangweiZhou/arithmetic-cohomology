module
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-! Actual pullback preserves the structure-module unit. Inverse image on opens
is final because it preserves the terminal open; no open-immersion hypothesis is needed. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace ArithCoh.RelativeCanonical
variable {X Y : Scheme.{0}} (f : X ⟶ Y)

instance opensMap_final : (Opens.map f.base).Final := by
  let T : Discrete PUnit.{1} ⥤ Y.Opens := Functor.fromPUnit (⊤ : Y.Opens)
  haveI : T.Final := Functor.final_fromPUnit_of_isTerminal isTerminalTop
  haveI : (T ⋙ Opens.map f.base).Final := by
    change ((Functor.fromPUnit (⊤ : X.Opens)) : Discrete PUnit.{1} ⥤ X.Opens).Final
    exact Functor.final_fromPUnit_of_isTerminal isTerminalTop
  exact Functor.final_of_final_comp T _

/-- The canonical unit comparison is an actual sheaf isomorphism. -/
def pullbackUnitIso :
    (Scheme.Modules.pullback f).obj (SheafOfModules.unit Y.ringCatSheaf) ≅
      SheafOfModules.unit X.ringCatSheaf := by
  letI := SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal
    (F := Opens.map f.base) f.toRingCatSheafHom
  exact asIso (SheafOfModules.pullbackObjUnitToUnit
    (F := Opens.map f.base) f.toRingCatSheafHom)

end ArithCoh.RelativeCanonical

