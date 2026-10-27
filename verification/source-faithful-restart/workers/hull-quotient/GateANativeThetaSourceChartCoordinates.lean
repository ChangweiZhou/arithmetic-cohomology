import GateANativeThetaSourceCoefficientMap

/-!
UNVERIFIED DRAFT. Literal chart-coordinate expressions in the completion of
ONE retained original closure. The point v is an actual source point coordinate,
not a supplied evaluation map. Its marked Nth-power equation and the norm bounds
must be DERIVED at the original marked point before using these as integer
coordinates. In particular arbitrary marked z is not identified with qrootOf;
the possible half-period ratio delta (delta²=1) is retained.
-/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaSourceChartCoordinates
open NumberField Iut.LocalConstruct GateASourceConstTower.Actual
open GateANativeThetaSourceClosureMap
universe u
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (prime : Nat.Primes) [Fact (residueChar w = prime)]
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

/-- Image of the literal coherent source parameter at doubled level2N. -/
def rho (N : ℕ+) : ℂ_[prime] :=
  (transportedRoot D w prime htwo hw (2 * (N : ℕ)) : ℂ_[prime])

/-- Coordinate in chart -j of the ORIGINAL inversion-glued chain:
its actual overlap has x_(i+1)=rho*x_i. -/
def chartX (N : ℕ+) (j : ℕ) (v : Ωw D w) : ℂ_[prime] :=
  originalClosureCompleted D w prime v / rho D w prime htwo hw N ^ j

/-- Its second coordinate is prescribed by the ORIGINAL node relation. -/
def chartY (N : ℕ+) (j : ℕ) (v : Ωw D w) : ℂ_[prime] :=
  rho D w prime htwo hw N / chartX D w prime htwo hw N j v

end Iut.SourceFaithful.GateANativeThetaSourceChartCoordinates
#print axioms Iut.SourceFaithful.GateANativeThetaSourceChartCoordinates.rho
#print axioms Iut.SourceFaithful.GateANativeThetaSourceChartCoordinates.chartX
#print axioms Iut.SourceFaithful.GateANativeThetaSourceChartCoordinates.chartY
