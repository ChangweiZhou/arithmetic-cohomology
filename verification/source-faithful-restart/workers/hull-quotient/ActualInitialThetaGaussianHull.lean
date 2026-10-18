import ActualInitialThetaSourcePacket
import ActualGaussianInd2Hull
import ActualHullFrobenioidObject

/-!
# Original initial-Theta Gaussian/Ind2 regions reach actual determinant/cQ3 objects

III3.5(ii)(c),3.11(i)(a),(b),(Ind2); Remark3.9.5(i),(Ob3)-(Ob4).
There is no arbitrary admissibility input: the actual normalized Tate-root
Gaussian action and ALL actual additive source Ism maps have proved
admissibility and a least hull. This file chooses that hull on the ORIGINAL
initial datum's actual place tuples and forms its actual selected0-relative
determinant object and faithful cQ3 cover functor.

Scope: the original arithmetic Gaussian/Ind2 subfamily ONLY. The entireU
also requires the original full Kummer/Ind1 procession and noninvertible
Ind3 transitions. No equality with wholeU or final3.12 bound is asserted.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualInitialThetaGaussianHull

open NumberField CategoryTheory Iut.LocalConstruct Iut.Frobenioid
open ActualTautologicalLogFrobenioid ActualInitialThetaGaussianPilot
open ActualInitialThetaSourcePacket ActualGaussianInd2Hull
open scoped Pointwise

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (p : Nat.Primes) (L : NativeLogarithm p)
variable (htwo : Iut.TwoTorsionRational D) (i : GaussianLabel D) (t : SourceTuple D p i)

/-- The ORIGINAL actual native Gaussian/root/Ind2 region on this actual source tuple. -/
def region : Set (Tensor D.Kt (.finite p) (places D p i t)) :=
  ind2Images p L (places D p i t) (nativeGaussianRegion p L D htwo i (places D p i t))

/-- Admissibility is proved for these original arithmetic inputs, not assumed. -/
theorem region_admissible : region D p L htwo i t ∈ admissible (.finite p) (places D p i t) :=
  gaussianInd2_admissible p L D htwo i (places D p i t)

/-- The proved least hull, converted to its genuine tensor unit generator. -/
theorem region_hull_exists :
    ∃ a : (Tensor D.Kt (.finite p) (places D p i t))ˣ,
      region D p L htwo i t ⊆ (a : Tensor D.Kt (.finite p) (places D p i t)) • integral p (places D p i t) ∧
      ∀ b : (Tensor D.Kt (.finite p) (places D p i t))ˣ,
        region D p L htwo i t ⊆ (b : Tensor D.Kt (.finite p) (places D p i t)) • integral p (places D p i t) →
        (a : Tensor D.Kt (.finite p) (places D p i t)) • integral p (places D p i t) ⊆
          (b : Tensor D.Kt (.finite p) (places D p i t)) • integral p (places D p i t) := by
  obtain ⟨a, ha, hsub, hleast⟩ := exists_leastHull_finite p (places D p i t)
    (region_admissible D p L htwo i t)
  obtain ⟨a, rfl⟩ := ha
  exact ⟨a, hsub, fun b hb => hleast b b.isUnit hb⟩

/-- Actual hull unit is derived from the ORIGINAL Gaussian/Ind2 region. -/
def hullUnit : (Tensor D.Kt (.finite p) (places D p i t))ˣ :=
  Classical.choose (region_hull_exists D p L htwo i t)

/-- Exact original arithmetic region-to-hull containment. -/
theorem region_subset_hull : region D p L htwo i t ⊆
    (hullUnit D p L htwo i t : Tensor D.Kt (.finite p) (places D p i t)) • integral p (places D p i t) :=
  (Classical.choose_spec (region_hull_exists D p L htwo i t)).1

/-- Leastness is kept, so this is not merely an assigned containing arithmetic region. -/
theorem hull_least (b : (Tensor D.Kt (.finite p) (places D p i t))ˣ)
    (hb : region D p L htwo i t ⊆
      (b : Tensor D.Kt (.finite p) (places D p i t)) • integral p (places D p i t)) :
    (hullUnit D p L htwo i t : Tensor D.Kt (.finite p) (places D p i t)) • integral p (places D p i t) ⊆
      (b : Tensor D.Kt (.finite p) (places D p i t)) • integral p (places D p i t) :=
  (Classical.choose_spec (region_hull_exists D p L htwo i t)).2 b hb

/-- The actual native0field used in the source's relative determinant normalization. -/
def zeroLabel : Label D i := ⟨0, by omega⟩

/-- Actual source-oriented relative normalized determinant of that derived hull. -/
def determinantObject :=
  ActualHullFrobenioidObject.determinantObject p (places D p i t) (zeroLabel D i)
    (hullUnit D p L htwo i t)

/-- The FULL actual Galois covering base and structure-poly orbits remain attached. -/
def cQ3CoverFunctor :=
  ActualHullFrobenioidObject.cQ3CoverFunctor p (places D p i t) (zeroLabel D i)
    (hullUnit D p L htwo i t)

instance cQ3CoverFunctor_faithful : (cQ3CoverFunctor D p L htwo i t).Faithful :=
  ActualHullFrobenioidObject.cQ3CoverFunctor_faithful p (places D p i t) (zeroLabel D i)
    (hullUnit D p L htwo i t)

end Iut.SourceFaithful.ActualInitialThetaGaussianHull

-- Declaration-local axiom audit.
#print axioms Iut.SourceFaithful.ActualInitialThetaGaussianHull.region
#print axioms Iut.SourceFaithful.ActualInitialThetaGaussianHull.region_admissible
#print axioms Iut.SourceFaithful.ActualInitialThetaGaussianHull.region_hull_exists
#print axioms Iut.SourceFaithful.ActualInitialThetaGaussianHull.hullUnit
#print axioms Iut.SourceFaithful.ActualInitialThetaGaussianHull.region_subset_hull
#print axioms Iut.SourceFaithful.ActualInitialThetaGaussianHull.hull_least
#print axioms Iut.SourceFaithful.ActualInitialThetaGaussianHull.zeroLabel
#print axioms Iut.SourceFaithful.ActualInitialThetaGaussianHull.determinantObject
#print axioms Iut.SourceFaithful.ActualInitialThetaGaussianHull.cQ3CoverFunctor
#print axioms Iut.SourceFaithful.ActualInitialThetaGaussianHull.cQ3CoverFunctor_faithful
