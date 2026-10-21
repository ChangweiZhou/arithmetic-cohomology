import LocalSourceBindingNativeQ

/-!
# The same original q endpoint across every procession capsule

The common M and unchanged native rho already cancel each capsule's actual
relative degree. Together with LocalSourceBindingNativeQ's original-root
ambiguity lemma, this identifies the arithmetic endpoint across BOTH root
representatives and Gaussian capsules. No equality of whole source regions,
Kummer classes at distinct representatives, or horizontal Theta-links is used.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.LocalSourceBindingLabels
open NumberField CategoryTheory Iut.Anabelian Iut.Frobenioid
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes ActualThetaCoverEta
open ActualInitialThetaGaussianPilot ActualInitialThetaSourcePacket
open ActualThetaNativeEvaluationBinding ActualOriginalThetaQEvaluationPoints
open ActualOriginalThetaResidueLocal ActualOriginalThetaResiduePaths
open ActualOriginalQDeterminantNative ActualOriginalQDeterminantRoots
open ActualOriginalQDeterminantLocalization ActualGaloisMuFrobenioid
open LocalSourceBindingNativeQ

variable (D : Iut.InitialThetaData.{u}) (p : Nat.Primes)
variable (htwo : Iut.TwoTorsionRational D) (w : ModFiber D p)

/-- Actual original roots, capsules and formal-M-root choices all have the
same inverse-rho coordinate, using the original common M throughout. -/
theorem globalCoordinate_original_root_labels
    (i j : GaussianLabel D)
    (z z' : rootFiber D htwo (D.V.sectFin w.val))
    (Y : RootStages D p htwo i w z) (Z : RootStages D p htwo j w z') :
    globalCoordinate D p htwo i w z Y =
      globalCoordinate D p htwo j w z' Z := by
  rw [globalCoordinate_eq,globalCoordinate_eq,qDivisor_root_independent D p htwo w z z']

/-- The same original place weight retains the cross-capsule equality. -/
theorem arithmeticComponent_original_root_labels
    (i j : GaussianLabel D)
    (z z' : rootFiber D htwo (D.V.sectFin w.val))
    (Y : RootStages D p htwo i w z) (Z : RootStages D p htwo j w z') :
    arithmeticComponent D p htwo i w z Y =
      arithmeticComponent D p htwo j w z' Z := by
  unfold arithmeticComponent
  rw [globalCoordinate_original_root_labels D p htwo w i j z z' Y Z]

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
/-- The exact earlier source evaluation gives one all-N original Kummer
value and the fixed q endpoint in EVERY original procession capsule.
The representative q stays in the Kummer statement; only the appropriate
mu classes and actual arithmetic coordinates are identified with z. -/
theorem firstEvaluation_fixed_q_all_labels
    (hEval : HasNativeThetaEvaluationAt h27 D w.val A C H htwo hw z 1
      S1 gamma1 P1 S0 gamma0 P0 E tau htau) :
    ∃ q : rootFiber D htwo (D.V.sectFin w.val),
      IsRelativeNativeKummerValueAt h27 D w.val A C H htwo hw z 1
        S1 gamma1 P1 S0 gamma0 P0 E q.val ∧
      (∀ B : Base D p w,
        muMap (Functions D p w) B (qSection D p htwo w q B) =
          muMap (Functions D p w) B (qSection D p htwo w z B)) ∧
      (∀ (i j : GaussianLabel D) (Y : RootStages D p htwo i w q)
          (Z : RootStages D p htwo j w z),
        globalCoordinate D p htwo i w q Y =
          globalCoordinate D p htwo j w z Z ∧
        arithmeticComponent D p htwo i w q Y =
          arithmeticComponent D p htwo j w z Z) := by
  obtain ⟨q,hq,hmark,-⟩ := firstEvaluation_fixed_q_endpoint D p htwo w h27 A C H hw hb z
    S1 gamma1 P1 S0 gamma0 P0 E tau htau hEval
  refine ⟨q,hq,hmark,?_⟩
  intro i j Y Z
  exact ⟨globalCoordinate_original_root_labels D p htwo w i j q z Y Z,
    arithmeticComponent_original_root_labels D p htwo w i j q z Y Z⟩

end Iut.SourceFaithful.LocalSourceBindingLabels

#print axioms Iut.SourceFaithful.LocalSourceBindingLabels.globalCoordinate_original_root_labels
#print axioms Iut.SourceFaithful.LocalSourceBindingLabels.arithmeticComponent_original_root_labels
#print axioms Iut.SourceFaithful.LocalSourceBindingLabels.firstEvaluation_fixed_q_all_labels
