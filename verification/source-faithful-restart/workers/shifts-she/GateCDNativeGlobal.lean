import LocalSourceAssemblyNativeLogUniqueness
import LocalSourceBindingGlobalDegree

/-!
# Gate C's arithmetic target with the analytic log input discharged

The existing all-place collection is evaluated at the actual uniquely
constructed native logarithm family. NativeReconstruction remains the exact
separately named earlier input. No assertion identifies the resulting bounded
native-profile collection with Gate B's not-yet-constructed whole source family.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.GateCDNativeGlobal
open NumberField CategoryTheory Iut.Frobenioid
open ActualTautologicalLogFrobenioid ActualInitialThetaGaussianPilot
open ActualInitialThetaSourcePacket ActualOriginalNativeProfileGlobal

/-- The original analytic series determines one actual log at every prime. -/
def nativeLogs : ∀ p : Nat.Primes, NativeLogarithm p := fun p => by
  letI : Fact p.val.Prime := ⟨p.property⟩
  exact LocalSourceAssemblyNativeLogAnalysis.nativeLogarithm p.val

/-- A supplied exact analytic family is the constructed family, on the same
unit quotients and closure fields. This is not post-map additivity. -/
theorem logs_eq_native (logs : ∀ p : Nat.Primes, NativeLogarithm p) :
    logs = nativeLogs := by
  funext p
  letI : Fact p.val.Prime := ⟨p.property⟩
  exact LocalSourceAssemblyNativeLogUniqueness.eq_constructed p.val (logs p)

variable (D : Iut.InitialThetaData.{u}) (htwo : Iut.TwoTorsionRational D)
  (i : GaussianLabel D)

/-- The checked native-profile global object now has no analytic-log premise.
Its exact original reconstruction input remains visible. -/
def nativeGlobal
    (R : ActualInitialThetaInd1Procession.NativeReconstruction D nativeLogs) :
    GlobalRealified (ModField D) :=
  globalObject D nativeLogs htwo i R

/-- Every finite and arch localization of that SAME arithmetic object. -/
def nativeLocalization
    (R : ActualInitialThetaInd1Procession.NativeReconstruction D nativeLogs)
    (v : ActualArchGlobalLocalization.AllPlaces (F := ModField D)) :
    (ActualArchGlobalLocalization.realification D.V.sectFin v).obj
      ((collection D nativeLogs htwo i R).localObj v).obj ≅
    (ActualArchGlobalLocalization.localization D.V.sectFin v).obj
      (nativeGlobal D htwo i R) :=
  localizationIso D nativeLogs htwo i R v

/-- Any original analytic-log presentation transports to this same target,
with its reconstruction input transported rather than replaced by a new one. -/
theorem global_eq_native (logs : ∀ p : Nat.Primes, NativeLogarithm p)
    (R : ActualInitialThetaInd1Procession.NativeReconstruction D logs) :
    ∃ R' : ActualInitialThetaInd1Procession.NativeReconstruction D nativeLogs,
      globalObject D logs htwo i R = nativeGlobal D htwo i R' := by
  have h := logs_eq_native logs
  cases h
  exact ⟨R, rfl⟩

end Iut.SourceFaithful.GateCDNativeGlobal
#print axioms Iut.SourceFaithful.GateCDNativeGlobal.nativeLogs
#print axioms Iut.SourceFaithful.GateCDNativeGlobal.logs_eq_native
#print axioms Iut.SourceFaithful.GateCDNativeGlobal.nativeGlobal
#print axioms Iut.SourceFaithful.GateCDNativeGlobal.nativeLocalization
#print axioms Iut.SourceFaithful.GateCDNativeGlobal.global_eq_native
