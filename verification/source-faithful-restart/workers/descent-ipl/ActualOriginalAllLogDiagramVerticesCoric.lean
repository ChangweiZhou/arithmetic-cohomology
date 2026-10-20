import SourceThetaDataCarrier
import ActualOriginalAllLogDiagramVerticesCoreCovers
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Literal GLOBAL coric-function predicates on the SAME descended core

IUT I Remark3.1.7(i)-(ii), pp66–67 (overbars checked visually): kappa-coric
functions lie in the BASE function field L_C; infinity-kappa functions lie in
its algebraic closure and a positive power is kappa-coric. Here L=Fmod is
an actual number field. Hence a rational-function divisor is automatically
defined over a number field. This does NOT supply the local p-adic version,
where that number-field descent condition cannot be omitted.

The coarse coordinate is an exact earlier I3.1.7(i) input core.A equiv Fmod[X],
not a replacement line: the SAME CoreDescent retains the ORIGINAL root-stack
multiplicities. Strict critical points below are exactly the actual maximal
ideals with nontrivial stabilizer; the missing unique cusp is infinity.
An arbitrary set of 'coric' values or arbitrary owner-defined region is absent.
The predicate spells out nonzero/one-pole/two-zero/critical-root-of-unity data.
Source existence, coordinate independence and the full joint localization
algorithm remain earlier-source obligations, not declared proved by this file.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualOriginalAllLogDiagramVerticesCoric
open NumberField Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualOriginalAllLogDiagramVerticesFields
open ActualOriginalAllLogDiagramVerticesCore ActualOriginalAllLogDiagramVerticesCoreCovers
variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (S : CoreDescent h27 D)

/-- Source I3.1.7(i)'s genuine coarse-coordinate choice, on the SAME actual core. -/
abbrev CoarseCoordinate := S.core.A ≃ₐ[WholeField D] Polynomial (WholeField D)
variable (c : CoarseCoordinate h27 D S)

/-- This is the ACTUAL function field expressed through that genuine coordinate. -/
def rationalCoordinate : CoreFunctions h27 D S ≃ₐ[WholeField D] RatFunc (WholeField D) :=
  IsFractionRing.algEquivOfAlgEquiv c

abbrev ConstantsClosure := AlgebraicClosure (WholeField D)

/-- Actual closed point below a geometric finite coordinate, not an arbitrary label. -/
def pointIdeal (a : ConstantsClosure h27 D) : Ideal S.core.A :=
  RingHom.ker (((Polynomial.aeval a).comp c.toAlgHom).toRingHom)

/-- The finite strictly critical points of the ORIGINAL root-stack core. -/
def strictlyCritical (a : ConstantsClosure h27 D) : Prop :=
  (pointIdeal h27 D S c a).IsMaximal ∧ S.core.mult (pointIdeal h27 D S c a) ≠ 1

def numeratorValue (f : CoreFunctions h27 D S) (a : ConstantsClosure h27 D) :
    ConstantsClosure h27 D :=
  ((rationalCoordinate h27 D S c f).num).eval₂ (algebraMap (WholeField D) _) a

def denominatorValue (f : CoreFunctions h27 D S) (a : ConstantsClosure h27 D) :
    ConstantsClosure h27 D :=
  ((rationalCoordinate h27 D S c f).denom).eval₂ (algebraMap (WholeField D) _) a

def finiteValue (f : CoreFunctions h27 D S) (a : ConstantsClosure h27 D) : ConstantsClosure h27 D :=
  numeratorValue h27 D S c f a / denominatorValue h27 D S c f a

/-- Avoiding BOTH a zero and pole at the missing critical cusp at infinity. -/
def avoidsCusp (f : CoreFunctions h27 D S) : Prop :=
  (rationalCoordinate h27 D S c f).num.natDegree =
    (rationalCoordinate h27 D S c f).denom.natDegree

/-- Exactly ONE geometric pole, while infinity is excluded separately. -/
def onePole (f : CoreFunctions h27 D S) : Prop :=
  ∃ a : ConstantsClosure h27 D, ∀ b : ConstantsClosure h27 D,
    denominatorValue h27 D S c f b = 0 ↔ b = a

/-- At least TWO DISTINCT geometric zeros, on the genuine base-changed coarse curve. -/
def twoZeros (f : CoreFunctions h27 D S) : Prop :=
  ∃ a b : ConstantsClosure h27 D, a ≠ b ∧
    numeratorValue h27 D S c f a = 0 ∧ numeratorValue h27 D S c f b = 0

/-- Literal global kappa-coric predicate; no closure under multiplication is asserted. -/
def KappaCoric (f : CoreFunctions h27 D S) : Prop :=
  f ≠ 0 ∧ avoidsCusp h27 D S c f ∧
  ((¬ ∃ a : WholeField D, rationalCoordinate h27 D S c f = RatFunc.C a) →
    onePole h27 D S c f ∧ twoZeros h27 D S c f) ∧
  ∀ a : ConstantsClosure h27 D, strictlyCritical h27 D S c a →
    numeratorValue h27 D S c f a ≠ 0 ∧ denominatorValue h27 D S c f a ≠ 0 ∧
    IsOfFinOrder (finiteValue h27 D S c f a)

/-- Positive root condition in the ACTUAL algebraic closure of THIS core function field. -/
def InfinityCoric (x : Closure h27 D S) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ f : CoreFunctions h27 D S,
    KappaCoric h27 D S c f ∧ x^n = algebraMap (CoreFunctions h27 D S) _ f

/-- Actual algebraic constants inside the SAME function-field closure. -/
abbrev AlgebraicConstants := algebraicClosure (WholeField D) (Closure h27 D S)

/-- Global infinity-kappa^x condition, retaining actual algebraic constant coefficients. -/
def InfinityCoricTimesConstant (x : Closure h27 D S) : Prop :=
  ∃ a : (AlgebraicConstants h27 D S)ˣ,
    InfinityCoric h27 D S c (((a : AlgebraicConstants h27 D S) : Closure h27 D S) * x)

/-- ALL positive-root choices are retained under genuine function-field Galois action. -/
theorem infinityCoric_galois (sigma : RationalGalois h27 D S)
    {x : Closure h27 D S} (hx : InfinityCoric h27 D S c x) :
    InfinityCoric h27 D S c (sigma x) := by
  obtain ⟨n,hn,f,hf,hpow⟩ := hx
  refine ⟨n,hn,f,hf,?_⟩
  rw [← map_pow,hpow,sigma.commutes]

/-- The literal source critical-value condition has not discarded the native function. -/
theorem kappaCoric_critical_value {f : CoreFunctions h27 D S}
    (hf : KappaCoric h27 D S c f) (a : ConstantsClosure h27 D)
    (ha : strictlyCritical h27 D S c a) :
    IsOfFinOrder (finiteValue h27 D S c f a) := (hf.2.2.2 a ha).2.2
/-- The actual identity function satisfies every literal source condition. -/
theorem kappaCoric_one : KappaCoric h27 D S c 1 := by
  refine ⟨one_ne_zero,by simp [avoidsCusp],?_,?_⟩
  · intro h
    exact (h ⟨1,by simp⟩).elim
  · intro a _
    simp [numeratorValue,denominatorValue,finiteValue]

/-- Every actual root of unity is retained, with no fixed root chosen. -/
theorem torsion_infinityCoric {x : Closure h27 D S} (hx : IsOfFinOrder x) :
    InfinityCoric h27 D S c x := by
  obtain ⟨n,hn,hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  exact ⟨n,hn,1,kappaCoric_one h27 D S c,hpow.trans (map_one _).symm⟩

/-- Taking ANY genuine positive root stays in the literal infinity-coric family. -/
theorem infinityCoric_root {x y : Closure h27 D S}
    (hx : InfinityCoric h27 D S c x) {m : ℕ} (hm : 0 < m) (hy : y ^ m = x) :
    InfinityCoric h27 D S c y := by
  obtain ⟨n,hn,f,hf,hpow⟩ := hx
  exact ⟨m*n,Nat.mul_pos hm hn,f,hf,by rw [pow_mul,hy,hpow]⟩

/-- Source divisibility is furnished by the actual algebraically closed function field. -/
theorem infinityCoric_divisible {x : Closure h27 D S}
    (hx : InfinityCoric h27 D S c x) {m : ℕ} (hm : 0 < m) :
    ∃ y : Closure h27 D S, InfinityCoric h27 D S c y ∧ y ^ m = x := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq x hm
  exact ⟨y,infinityCoric_root h27 D S c hx hm hy,hy⟩
end Iut.SourceFaithful.ActualOriginalAllLogDiagramVerticesCoric
