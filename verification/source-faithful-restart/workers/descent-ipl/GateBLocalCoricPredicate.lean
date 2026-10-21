import GateBOriginalKappaSolLocalization

/-! Independent local κ-coric predicate on ACTUAL native core rational values,
using arbitrary local coefficient polynomials in the original derived chart.
This is a partial pseudo-monoid source: multiplication of all pairs is not
asserted. The global coarse-coordinate choice remains explicit. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
universe u
namespace Iut.SourceFaithful.GateBLocalCoricPredicate
open Iut.Anabelian NumberField Polynomial
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open ActualOriginalAllLogDiagramVerticesCoric LocalSourceAssemblyCoricLocalization
open LocalSourceAssemblyCoricSupport LocalSourceAssemblyCoricPointIdeals
open LocalSourceAssemblyNativeCoreBaseChange GateBCompletedCoreNormalization
variable (h27 : AffOrbicurve.CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (S : CoreDescent h27 D) (c : CoarseCoordinate h27 D S)
  (w : FinitePlace (WholeField D))
include h27
local notation "Kw" => Iut.localCompletion (D.V.sectFin w)
local notation "Ω" => FunctionClosure h27 D w
local notation "P" => PadicAlgCl (ActualNonarchPrimeStrip.prime D w)
local instance : Algebra (WholeField D) Kw := (finiteValue D w).toAlgebra
local instance : SMul (WholeField D) Kw := (finiteValue D w).toAlgebra.toSMul
local instance : Module (WholeField D) Kw := (finiteValue D w).toAlgebra.toModule

/-- Literal original local coarse coordinate, not an independently supplied chart. -/
def chart : LocalCoreRing D w ≃ₐ[Kw] Polynomial Kw :=
  localCoordinate h27 D S c w (coreCoordinateBaseChange h27 D S w)

/-- Coefficients enter the SAME native p-adic constant closure. -/
def polynomialInClosure (N : Polynomial Kw) : Polynomial P :=
  coordinateInClosure h27 D S c w (coreCoordinateBaseChange h27 D S w)
    ((chart h27 D S c w).symm N)

/-- Whole generic rational value, with no point evaluation or denominator extension. -/
def rationalValue (N Q : Polynomial Kw) : Ω :=
  completedCoreValue h27 D S w ((chart h27 D S c w).symm N) /
    completedCoreValue h27 D S w ((chart h27 D S c w).symm Q)

/-- Local source Remark3.1.7 κ-coric conditions, independently of any chosen
global function. Coprime polynomials represent the actual divisor, whose finite
support must be number-field-defined, and the cusp/ALL strict critical points
are retained. Rational functions with arbitrary local coefficients are allowed
only when they satisfy these actual conditions. -/
def LocalKappaCoric (y : Ω) : Prop :=
  ∃ N Q : Polynomial Kw, N ≠ 0 ∧ Q ≠ 0 ∧ IsCoprime N Q ∧
    y = rationalValue h27 D S c w N Q ∧ N.natDegree = Q.natDegree ∧
    (∀ x : P, (polynomialInClosure h27 D S c w N).eval x = 0 ∨
      (polynomialInClosure h27 D S c w Q).eval x = 0 → IsAlgebraic ℚ x) ∧
    ((¬ ∃ a : Kw, y = algebraMap Kw Ω a) →
      (∃ a : P, ∀ x : P, (polynomialInClosure h27 D S c w Q).eval x = 0 ↔ x = a) ∧
      (∃ a b : P, a ≠ b ∧ (polynomialInClosure h27 D S c w N).eval a = 0 ∧
        (polynomialInClosure h27 D S c w N).eval b = 0)) ∧
    (∀ x : P, (localPointIdeal h27 D S c w x).IsMaximal →
      (GateBCoreMultiplicityTransport.LocalizedCore D w).mult
        (localPointIdeal h27 D S c w x) ≠ 1 →
      (polynomialInClosure h27 D S c w N).eval x ≠ 0 ∧
      (polynomialInClosure h27 D S c w Q).eval x ≠ 0 ∧
      IsOfFinOrder ((polynomialInClosure h27 D S c w N).eval x /
        (polynomialInClosure h27 D S c w Q).eval x))

/-- All actual root choices inside the SAME original function closure. -/
def LocalInfinityCoric (y : Ω) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ f : Ω, LocalKappaCoric h27 D S c w f ∧ y ^ n = f

/-- Exact partial product relation, not closure of all pairs. -/
def localCoricProduct (x y z : {a : Ω // LocalInfinityCoric h27 D S c w a}) : Prop :=
  x.val * y.val = z.val

end Iut.SourceFaithful.GateBLocalCoricPredicate
