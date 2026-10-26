module
public import FaltingsRRSystemComplexMapCompatibility
public import RequestProject.PNCohomology.SheafCechMapCore
public import FaltingsRRSectionRestrictionCompatibility
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import RequestProject.PNSerreDuality.SheafCechComplex
/-! UNCOMPILED import-compatibility preparation for the fixed arithmetic-to-complex H0/H1 comparison inside RR. Original declarations and proof bodies are unchanged. Existing accepted core and compatibility owners are used to avoid duplicate declarations. This file is not a checked theorem or an RR proof. -/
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
