module
public import RequestProject.PNSerreDuality.SheafCechComplex
public import RequestProject.PNCohomology.CechResolution
public import Mathlib.LinearAlgebra.Isomorphisms
public import FaltingsRRCechCohomologyCompatibility
/-! The positive-degree cohomology of the actual base-linear Cech complex,
identified through the accepted Cech-to-Ext class map. -/
@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Abelian Opposite TopologicalSpace
open ArithCoh.CechSys ArithCoh.SheafCech ArithCoh.CechRes ArithCoh.SheafCoh
namespace ArithCoh.PNSerre
variable {X : TopCat.{0}} {ι : Type} [LinearOrder ι] [Fintype ι]
variable {R : Type} [CommRing R]
variable {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
variable (ρ : SheafRAction R F) (O : OpenSys X ι)
variable [EnoughInjectives (Sh X)] [HasExt.{0} (Sh X)]
variable (hcov : O.O ∅ ≤ ⨆ i, O.O {i})
variable (hacyc : ∀ I : Finset ι, I.Nonempty → ∀ j, 0 < j → Subsingleton (F.H' j (O.O I)))
include hacyc
end ArithCoh.PNSerre
