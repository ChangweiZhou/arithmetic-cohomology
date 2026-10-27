import Iut.SourceFaithful.Algebra.RootLocalizationKernel
import GateANativeThetaSheetRootOpen

/-! Instantiate Aristotle K2 on the ORIGINAL doubled root charts. The overlap
is localized at the literal image of the original root, without replacing the
source by a rational-function open. This is local compatibility, not TempObj. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open AlgebraicGeometry FormalSpectrum RestrictedLaurentSeries
universe u
namespace Iut.SourceFaithful.GateANativeThetaRootKernelBridge
open NumberField Iut.LocalConstruct ActualNativeTateBase
open GateANodeCuspTheta GateANodePolynomialBackward
open GateACuspRootAlgebra GateANativeThetaSheetDoubleRoot
open GateANativeThetaSheetRootOpen GateANativeThetaSheetTauRatio
section Generic
variable (R : Type u) [CommRing R] [IsNoetherianRing R]
  (I : Ideal R) (q : R) (hq : q ∈ I) {N : ℕ} (hN : 0 < N) (i : ℤ)
  (τ0 τ1 : annulusAlgebra R I q)
  (hτ : overlapQuotHom R I q (IsNoetherian.noetherian I) τ0 =
    (doubledOverlapUnit R I : RestrictedLaurentSeries R I) *
      backwardMap R I q (IsNoetherian.noetherian I) τ1)

/-- A checked local coefficient transition suffices; no source evaluation is assumed. -/
def localRootData : GateAKernels.Task2.RootData
    (DoubledRootAlg R I q hq hN i) (DoubledRootAlg R I q hq hN (i+1))
    (RootAlg (overlapQuotHom R I q (IsNoetherian.noetherian I)
      (doubledCoeff R I q hq hN i)) N) where
  f := doubledForward R I q hq hN i
  b := doubledBackward R I q hq hN i
  xi0 := AdjoinRoot.root _
  xi1 := AdjoinRoot.root _
  tau0 := AdjoinRoot.of _ τ0
  tau1 := AdjoinRoot.of _ τ1
  T := AdjoinRoot.of _ (GateANodeCuspTheta.overlapUnitT R I : RestrictedLaurentSeries R I)
  root := by
    simpa only [doubledOverlapUnit, Units.val_pow_eq_pow_val, map_pow] using
      doubled_root_relation R I q hq hN i
  cross := by
    simp only [doubledForward, doubledBackward, forwardRoot_of, backwardRoot_of]
    rw [hτ, map_mul, ← doubledForward, ← doubledBackward, doubled_root_relation]
    ring
end Generic

variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)
  {N : ℕ} (hN : 0 < N) (i : ℤ)

abbrev OriginalOverlapRoot := RootAlg
  (overlapQuotHom (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
    (IsNoetherian.noetherian _)
    (doubledCoeff (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
      (parameter_mem D w htwo hw) hN i)) N

def originalRootData : GateAKernels.Task2.RootData
    (OriginalRootRing D w htwo hw hN i)
    (OriginalRootRing D w htwo hw hN (i+1))
    (OriginalOverlapRoot D w htwo hw hN i) :=
  localRootData (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
    (parameter_mem D w htwo hw) hN i (tauCoeff D w htwo hw i)
    (tauCoeff D w htwo hw (i+1)) (tauCoeff_transition D w htwo hw i)

/-- The overlap is precisely the principal open at the original forward root. -/
abbrev OriginalOverlapOpen := (originalRootData D w htwo hw hN i).L

/-- Backward-root invertibility is derived, not supplied. -/
theorem original_backwardRoot_isUnit :
    IsUnit ((originalRootData D w htwo hw hN i).ell
      ((originalRootData D w htwo hw hN i).b (xi D w htwo hw hN (i+1)))) :=
  (originalRootData D w htwo hw hN i).isUnit_ell_b_xi1

/-- K2 applied to the actual original tau/xi coordinates and actual overlap maps. -/
theorem original_signedCoordinate_adjacent :
    (originalRootData D w htwo hw hN i).fOpen
        (signedCoordinate D w htwo hw hN i) =
      (originalRootData D w htwo hw hN i).bOpen
        (signedCoordinate D w htwo hw hN (i+1)) :=
  (originalRootData D w htwo hw hN i).fOpen_signed0_eq_bOpen_signed1

end Iut.SourceFaithful.GateANativeThetaRootKernelBridge
#print axioms Iut.SourceFaithful.GateANativeThetaRootKernelBridge.originalRootData
#print axioms Iut.SourceFaithful.GateANativeThetaRootKernelBridge.original_backwardRoot_isUnit
#print axioms Iut.SourceFaithful.GateANativeThetaRootKernelBridge.original_signedCoordinate_adjacent
