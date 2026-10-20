import ActualInitialThetaWeightedCofinite
import ActualInitialThetaWeightedLocal
import ActualInitialThetaWeightedArchLines

/-!
# Direct ORIGINAL initial-Theta weighted determinant application at ALL places

Finite members are the original Gaussian/Ind2 hull determinants at EVERY
rational prime, grouped by their original selected0 place, with the original
integer source weights. Their finite support is PROVED, not assumed.
Arch members come from the original completion tensor pi-ball hulls and
literal source-weighted tensor products of their actual exterior determinant
lines. The existing all-place arithmetic constructor supplies ONE actual
global object and ALL localization isomorphisms from these inputs.

Scope: the arithmetic Gaussian/Ind2 subfamily and arch shell/hull operation.
This is not an identification with the whole U, full all-log/Ind3 family,
original marked Theta gluing, or the final fixed-q-volume comparison.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualInitialThetaWeightedGlobal
open CategoryTheory NumberField Iut.Frobenioid
open ActualTautologicalLogFrobenioid ActualInitialThetaGaussianPilot
open ActualInitialThetaSourcePacket ActualInitialThetaWeightedSupport
open ActualInitialThetaWeightedCofinite ActualInitialThetaWeightedArchLines

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (logs : ∀ p : Nat.Primes, NativeLogarithm p)
variable (htwo : Iut.TwoTorsionRational D) (i : GaussianLabel D) (QI : Iut.QPilotInputs D)

local instance (w : InfinitePlace (ModField D)) : Module.Finite ℂ (WeightedLine D i w) :=
  weighted_finite D i w
local instance (w : InfinitePlace (ModField D)) : NormedAddCommGroup (WeightedLine D i w) :=
  weighted_normedGroup D i w
local instance (w : InfinitePlace (ModField D)) : NormedSpace ℂ (WeightedLine D i w) :=
  weighted_normedSpace D i w

/-- The ORIGINAL native inverse determinant section is retained BEFORE mu,
at every actual selected-field Galois cover. It is not relabelled as the q pilot. -/
def nativeFiniteSection (w : FinitePlace (ModField D))
    (A : ActualInitialThetaWeightedLocal.Base D
      (ActualNonarchGlobalCollection.placePrime w) ⟨w, rfl⟩) :=
  ActualInitialThetaWeightedLocal.inverseSection D
    (ActualNonarchGlobalCollection.placePrime w)
    (logs (ActualNonarchGlobalCollection.placePrime w)) htwo i ⟨w, rfl⟩ A

/-- Actual local divisor of the retained section is the prescribed original B_w. -/
theorem nativeFiniteSection_divisor (w : FinitePlace (ModField D))
    (A : ActualInitialThetaWeightedLocal.Base D
      (ActualNonarchGlobalCollection.placePrime w) ⟨w, rfl⟩) :
    (ActualInitialThetaWeightedLocal.Divisor D
      (ActualNonarchGlobalCollection.placePrime w) ⟨w, rfl⟩).app A
        (nativeFiniteSection D logs htwo i w A) = (allFiniteObject D logs htwo i w).α :=
  ActualInitialThetaWeightedLocal.inverseSection_divisor D
    (ActualNonarchGlobalCollection.placePrime w)
    (logs (ActualNonarchGlobalCollection.placePrime w)) htwo i ⟨w, rfl⟩ A

/-- CONCRETE original-data application: no unspecified local family or support input. -/
def collection :=
  ActualArchGlobalLocalization.determinantCollection D.V.sectFin
    (allFiniteObject D logs htwo i) (allFiniteObject_base D logs htwo i)
    (WeightedLine D i) (weightedAction D i) (allFinite_support D htwo i QI logs)

/-- The single actual global realified arithmetic object obtained from these original inputs. -/
def globalObject : GlobalRealified (ModField D) := (collection D logs htwo i QI).globalObj

/-- The exact original native finite coefficient, with the proved native rho scale. -/
theorem global_finite_coordinate (w : FinitePlace (ModField D)) :
    (globalObject D logs htwo i QI).α.1 w =
      (ActualInitialThetaWeightedDeterminant.divisor D
        (ActualNonarchGlobalCollection.placePrime w)
        (logs (ActualNonarchGlobalCollection.placePrime w)) htwo i ⟨w, rfl⟩ : ℝ) /
          ActualNonarchGlobalCollection.scale D.V.sectFin w := rfl

/-- Every prescribed arch determinant metric survives in the SAME global object. -/
theorem global_arch_coordinate (w : InfinitePlace (ModField D)) :
    (globalObject D logs htwo i QI).α.2 w =
      Real.log ‖LinearMap.det (weightedAction D i w).toLinearMap‖ /
        ActualArchGlobalLocalization.archScale w :=
  ActualArchGlobalLocalization.determinantCollection_arch_coordinate D.V.sectFin
    (allFiniteObject D logs htwo i) (allFiniteObject_base D logs htwo i)
    (WeightedLine D i) (weightedAction D i) (allFinite_support D htwo i QI logs) w

/-- The prescribed, derived source arch data remain strictly positive globally. -/
theorem global_arch_pos (w : InfinitePlace (ModField D)) :
    0 < (globalObject D logs htwo i QI).α.2 w := by
  rw [global_arch_coordinate, weighted_determinant]
  exact div_pos (Real.log_pos (coefficient_norm_gt_one D i w))
    (ActualArchGlobalLocalization.archScale_pos w)

end Iut.SourceFaithful.ActualInitialThetaWeightedGlobal
