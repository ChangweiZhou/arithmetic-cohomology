module
public import RequestProject.PNSerreDuality.SystemComplexMap
public import RequestProject.PNCohomology.SheafCech
public import RequestProject.BaseLinear.SheafAction
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import FaltingsRRSheafCechComplexCompatibility
/-! Actual base-linear sheaf Cech complexes, with the existing differential unchanged. -/
@[expose] public section
noncomputable section
open CategoryTheory Opposite TopologicalSpace
open ArithCoh.CechSys ArithCoh.SheafCech ArithCoh.SheafCoh
namespace ArithCoh.PNSerre
universe u v w
variable {X : TopCat.{u}} {ι : Type v} [LinearOrder ι]
variable {R : Type w} [CommRing R]
variable {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
variable (ρ : SheafRAction R F) (O : OpenSys X ι)
variable {G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
end ArithCoh.PNSerre
