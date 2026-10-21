import LocalSourceBindingLabels
import LocalSourceBindingIntegralRoots

/-!
# The native first theta evaluation retains the fixed integral q endpoint

The exact earlier native evaluation on the SAME residue/path/H-lifts and
coherent eta system supplies an original root q. The proved native integer
unit ambiguity identifies its actual q-line, full tensor structure lattices
and determinant ideals with the originally fixed root z, in addition to the
own-mu and inverse-rho arithmetic coordinates.

The all-N Kummer value remains q itself. This does not construct the canonical
source evaluation witness, identify nonlinear horizontal links, assume a
whole-source containment, or prove E1/E2 or Corollary 3.12.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.LocalSourceBindingIntegralEvaluation
open NumberField CategoryTheory Iut.Anabelian Iut.Frobenioid
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes ActualThetaCoverEta
open ActualInitialThetaGaussianPilot ActualInitialThetaSourcePacket
open ActualInitialThetaWeightedDeterminant
open ActualThetaNativeEvaluationBinding ActualOriginalThetaQEvaluationPoints
open ActualOriginalThetaResidueLocal ActualOriginalThetaResiduePaths
open ActualOriginalQDeterminantStructure ActualOriginalQDeterminantNative
open ActualOriginalQDeterminantRoots ActualOriginalQDeterminantLocalization
open ActualOriginalQDeterminantTensorTwist ActualGaloisMuFrobenioid
open LocalSourceBindingLabels LocalSourceBindingIntegralRoots

variable (D : Iut.InitialThetaData.{u}) (p : Nat.Primes)
variable (htwo : Iut.TwoTorsionRational D) (w : ModFiber D p)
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
/-- Exact source-to-integral-endpoint consumer. Root choice, all capsules,
formal M-root choices, own-mu maps and the original rho/degree weights stay
in their original domains; none is replaced by a numerical surrogate. -/
theorem firstEvaluation_fixed_integral_q_endpoint
    (hEval : HasNativeThetaEvaluationAt h27 D w.val A C H htwo hw z 1
      S1 gamma1 P1 S0 gamma0 P0 E tau htau) :
    ∃ q : rootFiber D htwo (D.V.sectFin w.val),
      IsRelativeNativeKummerValueAt h27 D w.val A C H htwo hw z 1
        S1 gamma1 P1 S0 gamma0 P0 E q.val ∧
      (∀ B : Base D p w,
        muMap (Functions D p w) B (qSection D p htwo w q B) =
          muMap (Functions D p w) B (qSection D p htwo w z B)) ∧
      qLine D p htwo w q = qLine D p htwo w z ∧
      (∀ (i : GaussianLabel D) (t : Tail D p i),
        qTensorLattice D p htwo i w t q = qTensorLattice D p htwo i w t z) ∧
      (∀ i j : GaussianLabel D,
        determinantIdeal D p htwo i w q = determinantIdeal D p htwo j w z) ∧
      (∀ (i j : GaussianLabel D) (Y : RootStages D p htwo i w q)
          (Z : RootStages D p htwo j w z),
        globalCoordinate D p htwo i w q Y = globalCoordinate D p htwo j w z Z ∧
          arithmeticComponent D p htwo i w q Y = arithmeticComponent D p htwo j w z Z) := by
  obtain ⟨q,hq,hmu,hcoord⟩ := firstEvaluation_fixed_q_all_labels D p htwo w h27
    A C H hw hb z S1 gamma1 P1 S0 gamma0 P0 E tau htau hEval
  exact ⟨q,hq,hmu,qLine_root_independent D p htwo w q z,
    fun i t => qTensorLattice_root_independent D p htwo w i t q z,
    fun i j => determinantIdeal_root_labels D p htwo w i j q z,hcoord⟩

end Iut.SourceFaithful.LocalSourceBindingIntegralEvaluation

#print axioms Iut.SourceFaithful.LocalSourceBindingIntegralEvaluation.firstEvaluation_fixed_integral_q_endpoint
