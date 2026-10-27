import GateANativeThetaSourceIdeal
import GateANativeThetaSourceChartCoordinates

/-!
Source-only draft. The node parameter below is the image of the ORIGINAL
actualTower parameter at level 2N, in the SAME completed integer target.
It does not select another root and does not assert a completed-node map.
The marked coordinates still require their original point equations/bounds.
-/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaSourceNodeCoordinates
open NumberField Iut.LocalConstruct
open GateASourceConstTower.Actual GateANativeThetaCompletedIntegers
open GateANativeThetaSourceCoefficientMap GateANativeThetaSourceIdeal
open GateANativeThetaSourceChartCoordinates
universe u
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (prime : Nat.Primes) [Fact (residueChar w = prime)]
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

/-- Source coefficients are indexed by doubled level 2N; root exponent remains N. -/
def doubledLevel (N : ℕ+) : ℕ+ := ⟨2 * (N : ℕ), Nat.mul_pos two_pos N.pos⟩

/-- The literal original node parameter, sent by the already constructed map. -/
def rhoInteger (N : ℕ+) : CompletedIntegers prime :=
  coefficientMap D w prime htwo hw (doubledLevel N)
    ((actualTower D w htwo hw).q (doubledLevel N))

/-- Its field value is precisely the saved coherent chart parameter. -/
theorem rhoInteger_val (N : ℕ+) :
    (rhoInteger D w prime htwo hw N : ℂ_[prime]) = rho D w prime htwo hw N := by
  rfl

/-- The actual node parameter belongs to the exact image ideal, not a fixed p-ideal. -/
theorem rhoInteger_mem (N : ℕ+) :
    rhoInteger D w prime htwo hw N ∈
      imageIdeal D w prime htwo hw (doubledLevel N) := by
  exact Ideal.mem_map_of_mem (coefficientMap D w prime htwo hw (doubledLevel N))
    ((actualTower D w htwo hw).q_mem (doubledLevel N))


end Iut.SourceFaithful.GateANativeThetaSourceNodeCoordinates
#print axioms Iut.SourceFaithful.GateANativeThetaSourceNodeCoordinates.doubledLevel
#print axioms Iut.SourceFaithful.GateANativeThetaSourceNodeCoordinates.rhoInteger
#print axioms Iut.SourceFaithful.GateANativeThetaSourceNodeCoordinates.rhoInteger_val
#print axioms Iut.SourceFaithful.GateANativeThetaSourceNodeCoordinates.rhoInteger_mem
