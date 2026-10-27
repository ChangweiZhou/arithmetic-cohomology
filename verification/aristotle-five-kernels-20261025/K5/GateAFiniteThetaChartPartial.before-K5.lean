import GateANativeThetaSourceChartCoordinates
import GateAFiniteThetaCompletedProduct

/-!
UNVERIFIED immediate original node-evaluation consumer. The literal adic finite
products specialize at the SAVED original chart coordinates, with chart label
-j and q=rho^(2N). No completed-node map or desired analytic limit is assumed.
The original point v is not identified with qrootOf; delta is not set to one.
This is the finite-product equality needed before comparing the two accepted
limits, not a source RN/TempObj/model identification.
-/
noncomputable section
namespace Iut.SourceFaithful.GateAFiniteThetaChartPartial
open GateACuspThetaLimit GateANativeThetaSourceChartCoordinates

/-- Pure finite polynomial/division identity; even at x=0 no cancellation occurs. -/
lemma partialCorrection_div {K : Type*} [Field K] (a x : K) (M n : ℕ) :
    partialCorrection x (a/x) a M n =
      ∏ k ∈ Finset.range n,
        (1 - (a^M)^(k+1) * x^M) *
          (1 - (a^M)^(k+2) / x^M) := by
  apply Finset.prod_congr rfl
  intro k hk
  unfold thetaFactor
  have hfirst : a^((k+1)*M) = (a^M)^(k+1) := by
    rw [← pow_mul, Nat.mul_comm M (k+1)]
  have hsecond : a^((k+1)*M) * (a/x)^M = (a^M)^(k+2) / x^M := by
    rw [div_pow, mul_div_assoc, ← pow_add]
    congr 1
    rw [← pow_mul]
    congr 1
    ring
  rw [hsecond, hfirst]

open NumberField Iut.LocalConstruct
open GateANativeThetaSourceClosureMap
universe u
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (prime : Nat.Primes) [Fact (residueChar w = prime)]
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

/-- Literal finite analytic factors at the ORIGINAL chart -j coordinate. -/
def actualChartPartial (N : ℕ+) (j : ℕ) (v : Ωw D w) (n : ℕ) : ℂ_[prime] :=
  ∏ k ∈ Finset.range n,
    (1 - (rho D w prime htwo hw N ^ (2*(N:ℕ)))^(k+1) *
      chartX D w prime htwo hw N j v ^ (2*(N:ℕ))) *
    (1 - (rho D w prime htwo hw N ^ (2*(N:ℕ)))^(k+2) /
      chartX D w prime htwo hw N j v ^ (2*(N:ℕ)))

/-- Exact finite-product specialization, without assuming the desired infinite value. -/
lemma partialCorrection_chart (N : ℕ+) (j : ℕ) (v : Ωw D w) (n : ℕ) :
    partialCorrection (chartX D w prime htwo hw N j v)
      (chartY D w prime htwo hw N j v) (rho D w prime htwo hw N)
      (2*(N:ℕ)) n = actualChartPartial D w prime htwo hw N j v n := by
  exact partialCorrection_div _ _ _ _

end Iut.SourceFaithful.GateAFiniteThetaChartPartial
#print axioms Iut.SourceFaithful.GateAFiniteThetaChartPartial.partialCorrection_div
#print axioms Iut.SourceFaithful.GateAFiniteThetaChartPartial.partialCorrection_chart
