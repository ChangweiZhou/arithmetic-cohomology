import ActualInitialThetaWeightedDeterminant
import ActualNonarchGlobalCollection

/-!
# ORIGINAL finite-place weighted family and its genuine finite exceptional set

The local objects here come from the original Gaussian/Ind2 hulls at EVERY
rational prime, not a one-prime family filled by zero elsewhere. The finite
exceptional set is derived from the original bad-reduction locus, actual
ramification of K/Q and2. Outside it, original roots are torsion and actual
completion ramification indices are1. The analytic native-shell=O step and
its effect on the hull determinant are required before claiming finite
support of the actual family. That conclusion is not installed as a premise.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualInitialThetaWeightedSupport

open NumberField Iut.LocalConstruct Iut.Frobenioid
open ActualTautologicalLogFrobenioid ActualInitialThetaGaussianPilot
open ActualInitialThetaSourcePacket ActualInitialThetaWeightedDeterminant

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (logs : ∀ p : Nat.Primes, NativeLogarithm p)
variable (htwo : Iut.TwoTorsionRational D) (i : GaussianLabel D)

instance selectedOver (w : FinitePlace (ModField D)) :
    Fact (FinitePlace.LiesOver (D.V.sectFin w) w) := ⟨D.V.sectFin_liesOver w⟩

/-- Actual original weighted object at EVERY finite place, using its own original packet. -/
def allFiniteObject (w : FinitePlace (ModField D)) :
    ActualNonarchGlobalCollection.LocalOrdinary D.V.sectFin w :=
  determinantObject D (ActualNonarchGlobalCollection.placePrime w)
    (logs (ActualNonarchGlobalCollection.placePrime w)) htwo i ⟨w, rfl⟩

@[simp] theorem allFiniteObject_base (w : FinitePlace (ModField D)) :
    (allFiniteObject D logs htwo i w).base = OrbitObj.top := rfl

/-- Actual source bad primes, ramification primes and2; no comparison-dependent cutoff. -/
def exceptionalChars (QI : Iut.QPilotInputs D) : Finset ℕ := by
  classical
  exact Iut.badCharsOf D QI ∪ {2} ∪
    (ramified_finite (K := D.Kt)).toFinset.image residueChar

/-- The source arithmetic exception set really gives finitely many base places. -/
theorem exceptionalPlaces_finite (QI : Iut.QPilotInputs D) :
    {w : FinitePlace (ModField D) | residueChar w ∈ exceptionalChars D QI}.Finite := by
  classical
  have hf (n : ℕ) : {w : FinitePlace (ModField D) | residueChar w = n}.Finite := by
    haveI : Finite ↥{w : FinitePlace (ModField D) | residueChar w = n} :=
      fiber_finite (K := ModField D) n
    exact Set.toFinite {w : FinitePlace (ModField D) | residueChar w = n}
  have hu := (exceptionalChars D QI).finite_toSet.biUnion (fun n _ => hf n)
  apply hu.subset
  intro w hw
  exact Set.mem_iUnion.mpr ⟨residueChar w, Set.mem_iUnion.mpr ⟨hw, rfl⟩⟩

variable (p : Nat.Primes) (QI : Iut.QPilotInputs D)
variable (hp : (p : ℕ) ∉ exceptionalChars D QI)
include hp

theorem not_badChar : (p : ℕ) ∉ Iut.badCharsOf D QI := by
  classical
  intro h
  exact hp (Finset.mem_union_left _ (Finset.mem_union_left _ h))

theorem odd_prime : (p : ℕ) ≠ 2 := by
  intro h
  apply hp
  classical
  rw [h]
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))

/-- EVERY original selected tuple field is unramified at this good prime. -/
theorem tuple_ramIdx_one (t : SourceTuple D p i) (a : Label D i) :
    ramIdx D.Kt (D.V.sectFin (t a).val) = 1 := by
  classical
  by_contra h
  have hm : D.V.sectFin (t a).val ∈ (ramified_finite (K := D.Kt)).toFinset :=
    (ramified_finite (K := D.Kt)).mem_toFinset.mpr h
  apply hp
  apply Finset.mem_union_right
  apply Finset.mem_image.mpr
  refine ⟨D.V.sectFin (t a).val, hm, ?_⟩
  exact (Iut.residueChar_eq_of_liesOver (D.V.sectFin_liesOver (t a).val)).trans (t a).property

/-- The ORIGINAL Tate-root choice is1 at every good-prime source factor. -/
theorem tuple_qroot_one (t : SourceTuple D p i) (a : Label D i) :
    qrootUnit D htwo (D.V.sectFin (t a).val) = 1 := by
  apply Units.ext
  exact Iut.qrootOf_of_not D htwo
    (Iut.not_isBadK_of_notMem D QI
      (by
        rw [(Iut.residueChar_eq_of_liesOver (D.V.sectFin_liesOver (t a).val)).trans (t a).property]
        exact not_badChar D p QI hp))

/-- Keep ALL original roots: outside the finite set they are actual roots of unity. -/
theorem tuple_root_torsion (t : SourceTuple D p i) (a : Label D i)
    {z : (completionAt D.Kt (D.V.sectFin (t a).val))ˣ}
    (hz : z ∈ rootFiber D htwo (D.V.sectFin (t a).val)) :
    z ^ (2 * D.ℓ) = 1 := by
  change z ^ (2 * D.ℓ) = qrootUnit D htwo _ ^ (2 * D.ℓ) at hz
  rw [tuple_qroot_one D htwo i p QI hp t a, one_pow] at hz
  exact hz

end Iut.SourceFaithful.ActualInitialThetaWeightedSupport
