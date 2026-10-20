import ActualInitialThetaSourcePacket
import ActualSourceTensorHull
import ActualHullFrobenioidObject

/-!
# Actual initial-Theta native source structures reach their hull determinants

III3.11(i)(a), III Remark3.9.5(i),(Ob3)-(Ob4).
This instantiates the checked least-hull construction on the ORIGINAL
initial datum's monoanalytic integral tensor structures. Its actual selected
0-completion determinant gives an actual local Frobenioid and full cQ3 cover
functor, retaining Galois/base maps and full structure-poly orbits.

This is data(a)'s native source structure, NOT the whole sourceTheta region U.
The original all-Kummer/Ind1/noninvertible Ind3 output family must still be
constructed before this proves any part of the final3.12 comparison.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualInitialThetaSourceHull

open NumberField CategoryTheory Iut.LocalConstruct Iut.Frobenioid
open ActualTautologicalLogFrobenioid ActualInitialThetaGaussianPilot
open ActualInitialThetaSourcePacket ActualSourceInd2TensorAction ActualSourceTensorHull
open scoped Pointwise

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (p : Nat.Primes) (L : NativeLogarithm p)
variable (i : GaussianLabel D) (t : SourceTuple D p i)

/-- This actual initial-Theta native source tensor structure is admissible. -/
theorem native_admissible :
    (sourceTensorShell p L (places D p i t) : Set (Tensor D.Kt (.finite p) (places D p i t))) ∈
      admissible (.finite p) (places D p i t) :=
  sourceTensorShell_admissible p L (places D p i t)

/-- Actual hull generator obtained from the least hull, not assigned as a region label. -/
def hullUnit : (Tensor D.Kt (.finite p) (places D p i t))ˣ :=
  Classical.choose (sourceTensorShell_exists_leastHull p L (places D p i t))

/-- The literal native source integral structure is contained in this actual hull. -/
theorem native_subset_hull :
    (sourceTensorShell p L (places D p i t) : Set (Tensor D.Kt (.finite p) (places D p i t))) ⊆
      (hullUnit D p L i t : Tensor D.Kt (.finite p) (places D p i t)) • integral p (places D p i t) :=
  (Classical.choose_spec (sourceTensorShell_exists_leastHull p L (places D p i t))).1

/-- Its actual least-hull property is retained at the arithmetic application. -/
theorem native_hull_least (b : (Tensor D.Kt (.finite p) (places D p i t))ˣ)
    (hb : (sourceTensorShell p L (places D p i t) : Set (Tensor D.Kt (.finite p) (places D p i t))) ⊆
      (b : Tensor D.Kt (.finite p) (places D p i t)) • integral p (places D p i t)) :
    (hullUnit D p L i t : Tensor D.Kt (.finite p) (places D p i t)) • integral p (places D p i t) ⊆
      (b : Tensor D.Kt (.finite p) (places D p i t)) • integral p (places D p i t) :=
  (Classical.choose_spec (sourceTensorShell_exists_leastHull p L (places D p i t))).2 b hb

/-- Original0label selects the actual local ground field used for determinant normalization. -/
def zeroLabel : Label D i := ⟨0, by omega⟩

/-- Actual determinant object of this constructed source hull, with the source inverse orientation. -/
def determinantObject :=
  ActualHullFrobenioidObject.determinantObject p (places D p i t) (zeroLabel D i) (hullUnit D p L i t)

/-- The entire actual Galois covering category maps to the SAME native hull determinant. -/
def nativeCQ3CoverFunctor :=
  ActualHullFrobenioidObject.cQ3CoverFunctor p (places D p i t) (zeroLabel D i) (hullUnit D p L i t)

/-- Its original Galois-cover morphisms remain recoverable after local cQ3 decoration. -/
instance nativeCQ3CoverFunctor_faithful : (nativeCQ3CoverFunctor D p L i t).Faithful :=
  ActualHullFrobenioidObject.cQ3CoverFunctor_faithful p (places D p i t) (zeroLabel D i)
    (hullUnit D p L i t)

end Iut.SourceFaithful.ActualInitialThetaSourceHull

-- Declaration-local axiom audit.
#print axioms Iut.SourceFaithful.ActualInitialThetaSourceHull.native_admissible
#print axioms Iut.SourceFaithful.ActualInitialThetaSourceHull.hullUnit
#print axioms Iut.SourceFaithful.ActualInitialThetaSourceHull.native_subset_hull
#print axioms Iut.SourceFaithful.ActualInitialThetaSourceHull.native_hull_least
#print axioms Iut.SourceFaithful.ActualInitialThetaSourceHull.zeroLabel
#print axioms Iut.SourceFaithful.ActualInitialThetaSourceHull.determinantObject
#print axioms Iut.SourceFaithful.ActualInitialThetaSourceHull.nativeCQ3CoverFunctor
#print axioms Iut.SourceFaithful.ActualInitialThetaSourceHull.nativeCQ3CoverFunctor_faithful
