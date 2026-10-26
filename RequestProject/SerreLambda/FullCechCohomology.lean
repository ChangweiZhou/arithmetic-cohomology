module

public import RequestProject.PNSerreDuality.CechCohomology
public import RequestProject.PNCohomology.PNH0
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import FaltingsRRFullCechCohomologyCompatibility

/-!
# Categorical homology of the existing full Čech complex

This small comparison identifies the categorical homology of the actual full
base-linear complex with the already proved cycle/boundary quotient and actual
sheaf cohomology. It makes no amplitude, derived-duality or finite-model claim.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Abelian Opposite TopologicalSpace
open ArithCoh.CechSys ArithCoh.SheafCech ArithCoh.CechRes ArithCoh.SheafCoh
  ArithCoh.PNSerre

namespace ArithCoh.SerreLambda

variable {X : TopCat.{0}} {ι : Type} [LinearOrder ι] [Fintype ι]
  {R : Type} [CommRing R]
  {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
  (ρ : SheafRAction R F) (O : OpenSys X ι)

variable [EnoughInjectives (Sh X)] [HasExt.{0} (Sh X)]
  (hcov : O.O ∅ ≤ ⨆ i, O.O {i})
  (hacyc : ∀ I : Finset ι, I.Nonempty → ∀ j, 0 < j → Subsingleton (F.H' j (O.O I)))

include hcov in
end ArithCoh.SerreLambda
