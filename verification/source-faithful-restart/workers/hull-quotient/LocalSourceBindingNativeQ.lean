import SourceThetaDataCarrier
import ActualThetaNativeEvaluationBinding
import ActualOriginalQDeterminantLocalization

/-!
# From original native evaluation to the fixed original q endpoint

The exact earlier EtTh/IUTII evaluation input produces a genuine original
`2ℓ`-root. Its representative need not equal the root chosen for the arithmetic
endpoint. This file removes only that finite root ambiguity in EACH fixed
prequotient group's own mu quotient, and proves that the unchanged divisor,
common-M root coordinate and arithmetic component agree with the endpoint.

The actual original residue, all-cover path, H-lift and normalized all-N
Kummer evaluation remain explicit. No source witness, whole all-log diagram,
Theta-link, family containment, SHE, E1 or E2 is asserted or assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.LocalSourceBindingNativeQ
open NumberField CategoryTheory Iut.Anabelian Iut.Frobenioid
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes ActualThetaCoverEta
open ActualInitialThetaGaussianPilot ActualInitialThetaSourcePacket
open ActualThetaNativeEvaluationBinding ActualOriginalThetaQEvaluationPoints
open ActualOriginalThetaResidueLocal ActualOriginalThetaResiduePaths
open ActualOriginalQDeterminantNative ActualOriginalQDeterminantRoots
open ActualOriginalQDeterminantLocalization ActualGaloisMuFrobenioid

variable (D : Iut.InitialThetaData.{u}) (p : Nat.Primes)
variable (htwo : Iut.TwoTorsionRational D) (w : ModFiber D p)

/-- Root-choice equality is derived through the actual object's mu divisor map. -/
theorem qDivisor_root_independent
    (z z' : rootFiber D htwo (D.V.sectFin w.val)) :
    qDivisor D p htwo w z = qDivisor D p htwo w z' := by
  have h := congrArg
    ((divGalMu (PAdicGalois.GK p
      (ActualInitialThetaWeightedDeterminant.localField D p w))
      (PAdicGalois.ord p) (PAdicGalois.ord_smul p
        (ActualInitialThetaWeightedDeterminant.localField D p w))
      PAdicGalois.gammaQ).app OrbitObj.top)
    (qMu_root_independent D p htwo w z z' OrbitObj.top)
  exact h

/-- Both genuine original-root choices and all formal M-root choices retain
one inverse-rho coordinate. No replacement q^(1/d) or changed rho is used. -/
theorem globalCoordinate_original_root_independent
    (i : GaussianLabel D)
    (z z' : rootFiber D htwo (D.V.sectFin w.val))
    (Y : RootStages D p htwo i w z) (Z : RootStages D p htwo i w z') :
    globalCoordinate D p htwo i w z Y =
      globalCoordinate D p htwo i w z' Z := by
  rw [globalCoordinate_eq,globalCoordinate_eq,qDivisor_root_independent D p htwo w z z']

/-- The unchanged source arithmetic-degree weight is likewise independent
of the native evaluation's choice of a representative original root. -/
theorem arithmeticComponent_original_root_independent
    (i : GaussianLabel D)
    (z z' : rootFiber D htwo (D.V.sectFin w.val))
    (Y : RootStages D p htwo i w z) (Z : RootStages D p htwo i w z') :
    arithmeticComponent D p htwo i w z Y =
      arithmeticComponent D p htwo i w z' Z := by
  unfold arithmeticComponent
  rw [globalCoordinate_original_root_independent D p htwo w i z z' Y Z]

variable (h27 : AffOrbicurve.CanLift27.{u})
variable (A : ArithmeticProjection h27 D w.val) (C : GraphCharacter h27 D w.val)
variable (H : Subgroup (PiY h27 D w.val C))
variable (hw : w.val ∈ D.VBad) (hb : Iut.IsBadK D (D.V.sectFin w.val))
variable (z : rootFiber D htwo (D.V.sectFin w.val))
variable (S1 : OriginalPointResidue h27 D w.val htwo hw z 1)
variable (gamma1 : GeometricPath h27 D w.val htwo hw z 1 S1)
variable (P1 : NativeCoverPointLift h27 D w.val A C H htwo hw z 1 S1 gamma1)
variable (S0 : OriginalPointResidue h27 D w.val htwo hw z 0)
variable (gamma0 : GeometricPath h27 D w.val htwo hw z 0 S0)
variable (P0 : NativeCoverPointLift h27 D w.val A C H htwo hw z 0 S0 gamma0)
variable (E : CompatibleCoverEtaSystem h27 D w.val A C H)
variable (tau : (K h27 D w.val)ˣ) (htau : tau ^ 2 = -1)

include hb in
/-- The exact earlier source evaluation determines the SAME fixed original
q mark at EVERY orbit, together with its common-M determinant coordinates.
The all-N Kummer statement retains its actual root q; distinct representatives
are identified only after their appropriate mu quotients or native divisors. -/
theorem firstEvaluation_fixed_q_endpoint
    (hEval : HasNativeThetaEvaluationAt h27 D w.val A C H htwo hw z 1
      S1 gamma1 P1 S0 gamma0 P0 E tau htau) :
    ∃ q : rootFiber D htwo (D.V.sectFin w.val),
      IsRelativeNativeKummerValueAt h27 D w.val A C H htwo hw z 1
        S1 gamma1 P1 S0 gamma0 P0 E q.val ∧
      (∀ B : Base D p w,
        muMap (Functions D p w) B (qSection D p htwo w q B) =
          muMap (Functions D p w) B (qSection D p htwo w z B)) ∧
      (∀ (i : GaussianLabel D) (Y : RootStages D p htwo i w q)
          (Z : RootStages D p htwo i w z),
        globalCoordinate D p htwo i w q Y =
          globalCoordinate D p htwo i w z Z ∧
        arithmeticComponent D p htwo i w q Y =
          arithmeticComponent D p htwo i w z Z) := by
  obtain ⟨q,hq⟩ := firstEvaluation_native_q_class h27 D w.val A C H htwo hw z hb
    S1 gamma1 P1 S0 gamma0 P0 E tau htau hEval
  refine ⟨q,hq,fun B => qMu_root_independent D p htwo w q z B,?_⟩
  intro i Y Z
  exact ⟨globalCoordinate_original_root_independent D p htwo w i q z Y Z,
    arithmeticComponent_original_root_independent D p htwo w i q z Y Z⟩

end Iut.SourceFaithful.LocalSourceBindingNativeQ

#print axioms Iut.SourceFaithful.LocalSourceBindingNativeQ.qDivisor_root_independent
#print axioms Iut.SourceFaithful.LocalSourceBindingNativeQ.globalCoordinate_original_root_independent
#print axioms Iut.SourceFaithful.LocalSourceBindingNativeQ.arithmeticComponent_original_root_independent
#print axioms Iut.SourceFaithful.LocalSourceBindingNativeQ.firstEvaluation_fixed_q_endpoint
