import GateAThetaObjectSheafNaturality
import Iut.SourceFaithful.Algebra.RootCompletionKernel

/-!
UNVERIFIED actual formal-spectrum conclusion from the DERIVED finite-level
comap equations. The actual formal sheaf comap is not assumed to be a completed
map: M1/M2 and its actual inverse-limit factorization prove that assertion.
The returned kernel supplies only algebraic reassembly, not formal geometry.
Original root-overlap/model/marked-fibre specialization remains separate.
-/
noncomputable section
open AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateAThetaObjectCompletedNaturality
open GateAThetaObjectSheafNaturality
variable {R S : Type u} [CommRing R] [CommRing S]
  (I : Ideal R) (J : Ideal S) (φ : R →+* S) (hφ : I ≤ J.comap φ) (g : R)

/-- Theorem N for the ACTUAL formal sheaf comap and true completed localizations.
No overlap equality, level factorization, evaluation or desired value is assumed. -/
lemma completedOpenComap_eq_completedLocMap :
    completedOpenComap I J φ hφ g =
      GateAKernels.Task2.completedLocMap φ g I J
        (Ideal.map_le_iff_le_comap.mpr hφ) := by
  apply GateAKernels.Task2.eq_completionMap_of_levels_loc
    (Submonoid.powers g)
    (I.map (algebraMap R (Localization.Away g)))
    (J.map (algebraMap S (Localization.Away (φ g))))
    (GateAKernels.Task2.locMap φ g)
    (GateAKernels.Task2.map_locIdeal_le φ g I J (Ideal.map_le_iff_le_comap.mpr hφ))
    (completedOpenComap I J φ hφ g)
    (conjugatedLevelComap I J φ hφ g)
  · intro n a
    rw [conjugatedLevelComap_base, GateAKernels.Task2.locMap_algebraMap]
  · exact completedOpenComap_level I J φ hφ g

end Iut.SourceFaithful.GateAThetaObjectCompletedNaturality
#print axioms Iut.SourceFaithful.GateAThetaObjectCompletedNaturality.completedOpenComap_eq_completedLocMap
