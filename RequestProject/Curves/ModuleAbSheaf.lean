module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf

@[expose] public section
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace ArithCoh.Curves
variable {X : Scheme.{u}}

/-- The abelian sheaf underlying an `𝒪_X`-module. -/
abbrev modAb (L : X.Modules) : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  (SheafOfModules.toSheaf X.ringCatSheaf).obj L

end ArithCoh.Curves
