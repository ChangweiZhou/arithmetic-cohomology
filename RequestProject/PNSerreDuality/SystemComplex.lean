module
public import RequestProject.PNCohomology.CechSystem
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import FaltingsRelativeCechComplexCompatibility
/-! Categorical packaging of the already-proved finite Cech differential.
No second Cech resolution or new differential is introduced. -/
@[expose] public section
noncomputable section
open CategoryTheory ArithCoh.CechSys
namespace ArithCoh.PNSerre
universe u v w
variable {ι : Type u} [LinearOrder ι] {R : Type w} [CommRing R]
variable (S : System.{u,v,w} ι R)
end ArithCoh.PNSerre
