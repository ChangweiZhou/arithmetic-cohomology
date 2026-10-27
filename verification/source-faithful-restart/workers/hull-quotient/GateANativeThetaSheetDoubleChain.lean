import GateANativeThetaSheetDoubleRoot
import GateARootChainCuspCoeff

/-! UNVERIFIED DRAFT: excluded from the current compiler grant.
Actual inversion-chain gluing of the concrete doubled Nth-root charts.
No source TempObj, global source class or hJoint is inferred. -/
noncomputable section
open AlgebraicGeometry FormalSpectrum RestrictedLaurentSeries
universe u
namespace Iut.SourceFaithful.GateANativeThetaSheetDoubleRoot
open GateARootChainActual GateARootChainCuspCoeff
variable (R : Type u) [CommRing R] [IsNoetherianRing R]
  (I : Ideal R) (q : R) (hq : q ∈ I) {N : ℕ} (hN : 0 < N)

variable (hI : I.FG)

/-- Exact doubled cusp gluing data over the ORIGINAL inversion transition. -/
def doubledRootChainData : ActualRootChainData R I q hI N where
  θ := doubledCoeff R I q hq hN
  v i := cuspMultFun R I q hI i ^ 2
  coeff i := by
    simpa only [doubledCoeff, Units.val_pow_eq_pow_val, ← pow_mul] using
      cuspCoeff_law R I q hI hq (show 0 < 2*N from Nat.mul_pos (by decide) hN) i

/-- The constructed formal Nth-root cover of the actual doubled cusp section. -/
def doubledRootChainCover : FormalScheme.{u} :=
  (doubledRootChainData R I q hq hN hI).actualRootChainCover R I q hI hq hN

end Iut.SourceFaithful.GateANativeThetaSheetDoubleRoot
#print axioms Iut.SourceFaithful.GateANativeThetaSheetDoubleRoot.doubledRootChainData
#print axioms Iut.SourceFaithful.GateANativeThetaSheetDoubleRoot.doubledRootChainCover
