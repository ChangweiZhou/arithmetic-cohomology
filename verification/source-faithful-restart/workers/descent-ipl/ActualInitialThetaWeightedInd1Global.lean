import ActualInitialThetaWeightedInd1Common
import ActualOriginalInd1GoodSupport

/-!
# Direct original full-nonarch-Ind1 common-power ALL-PLACE application

The finite B_w are derived from the actual original full categorical Ind1
orbit of the SAME correlated Gaussian/root/Ind2 packet, with its proved least
hulls, true selected0-relative determinants and ORIGINAL source weights.
Their support is DERIVED using the actual good-prime shell/hull theorem.
The common power is ONE processionM D for ALL primes and Gaussian labels.
Arch data are literal common-power tensors of the original source exterior
determinant lines, with strictly positive prescribed metric contributions.
The existing all-place arithmetic constructor is APPLIED to these inputs.

Scope: full NONARCH categorical Ind1 and original arch shell/hull data.
No full arch procession, all-integer Ind3/log diagram, entire U, retained
Theta-link interpretation or fixed-native-q comparison is claimed.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualInitialThetaWeightedInd1Global
open NumberField Module CategoryTheory Iut.Frobenioid
open ActualTautologicalLogFrobenioid ActualInitialThetaGaussianPilot
open ActualInitialThetaSourcePacket ActualInitialThetaWeightedInd1Common

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG)
variable (logs : ∀ p : Nat.Primes, NativeLogarithm p)
variable (htwo : Iut.TwoTorsionRational D) (i : GaussianLabel D)
variable (R : ActualInitialThetaInd1Procession.NativeReconstruction D logs)
variable (QI : Iut.QPilotInputs D)

local instance (w : InfinitePlace (ModField D)) : Module.Finite ℂ (ArchLine D i w) :=
  arch_finite D i w
local instance (w : InfinitePlace (ModField D)) : NormedAddCommGroup (ArchLine D i w) :=
  arch_normedGroup D i w
local instance (w : InfinitePlace (ModField D)) : NormedSpace ℂ (ArchLine D i w) :=
  arch_normedSpace D i w

include QI in
/-- Support of the actual common-power family, DERIVED from actual original
good-prime arithmetic; no arbitrary bounded-region/support input. -/
theorem finite_support :
    (Function.support (ActualNonarchGlobalCollection.divisorCoordinate D.V.sectFin
      (allFiniteObject D logs htwo i R))).Finite := by
  apply (ActualOriginalInd1GoodSupport.allFinite_support D logs htwo i R QI).subset
  intro w hw
  by_contra hn
  have hz : ((ActualInitialThetaWeightedInd1Determinant.allFiniteObject
      D logs htwo i R w).α : ℝ) = 0 := by
    change ¬ ((ActualInitialThetaWeightedInd1Determinant.allFiniteObject
      D logs htwo i R w).α : ℝ) ≠ 0 at hn
    exact not_ne_iff.mp hn
  apply hw
  change (divisor D logs htwo i R (ActualNonarchGlobalCollection.placePrime w) ⟨w, rfl⟩ : ℝ) = 0
  rw [divisor_power]
  change _ * ((ActualInitialThetaWeightedInd1Determinant.allFiniteObject
    D logs htwo i R w).α : ℝ) = 0
  rw [hz,mul_zero]

/-- Preserve the actual original inverse determinant section at EVERY native
Galois cover, before the correct own-stage torsion quotient. -/
def nativeFiniteSection (w : FinitePlace (ModField D))
    (A : ActualInitialThetaWeightedInd1Local.Base D
      (ActualNonarchGlobalCollection.placePrime w) ⟨w, rfl⟩) :=
  inverseSection D logs htwo i R (ActualNonarchGlobalCollection.placePrime w) ⟨w, rfl⟩ A

theorem nativeFiniteSection_divisor (w : FinitePlace (ModField D))
    (A : ActualInitialThetaWeightedInd1Local.Base D
      (ActualNonarchGlobalCollection.placePrime w) ⟨w, rfl⟩) :
    (ActualInitialThetaWeightedInd1Local.Divisor D
      (ActualNonarchGlobalCollection.placePrime w) ⟨w, rfl⟩).app A
        (nativeFiniteSection D logs htwo i R w A) = (allFiniteObject D logs htwo i R w).α :=
  inverseSection_divisor D logs htwo i R
    (ActualNonarchGlobalCollection.placePrime w) ⟨w, rfl⟩ A

/-- ACTUAL original-data application, with proved support and derived common powers. -/
def collection :=
  ActualArchGlobalLocalization.determinantCollection D.V.sectFin
    (allFiniteObject D logs htwo i R) (allFiniteObject_base D logs htwo i R)
    (ArchLine D i) (archAction D i) (finite_support D logs htwo i R QI)

/-- ONE actual arithmetic global object retaining all localization isomorphisms. -/
def globalObject : GlobalRealified (ModField D) := (collection D logs htwo i R QI).globalObj

theorem global_finite_coordinate (w : FinitePlace (ModField D)) :
    (globalObject D logs htwo i R QI).α.1 w =
      (divisor D logs htwo i R (ActualNonarchGlobalCollection.placePrime w) ⟨w, rfl⟩ : ℝ) /
        ActualNonarchGlobalCollection.scale D.V.sectFin w := rfl

/-- The genuine common-power exterior determinant metric at EVERY infinite place. -/
theorem global_arch_coordinate (w : InfinitePlace (ModField D)) :
    (globalObject D logs htwo i R QI).α.2 w =
      Real.log ‖(ActualSourceCommonRootNormalization.archProcessionCoefficient D i w : ℂ)‖ /
        ActualArchGlobalLocalization.archScale w := by
  have h := ActualArchGlobalLocalization.determinantCollection_arch_coordinate D.V.sectFin
    (allFiniteObject D logs htwo i R) (allFiniteObject_base D logs htwo i R)
    (ArchLine D i) (archAction D i) (finite_support D logs htwo i R QI) w
  rw [arch_determinant] at h
  exact h

theorem global_arch_pos (w : InfinitePlace (ModField D)) :
    0 < (globalObject D logs htwo i R QI).α.2 w := by
  rw [global_arch_coordinate]
  exact div_pos (Real.log_pos (arch_coefficient_norm_gt_one D i w))
    (ActualArchGlobalLocalization.archScale_pos w)

end Iut.SourceFaithful.ActualInitialThetaWeightedInd1Global
