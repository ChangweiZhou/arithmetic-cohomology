module

public import RequestProject.Faltings.Calculus.DivisorZetaWeightedUnitBalance
public import RequestProject.Faltings.Calculus.DivisorZetaUnitOrbitSectionSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Order

@[expose] public section

/-!
# Faltings 1984 p.421: unit-quotiented *balanced* section representatives

The original fixed-class arithmetic divisor Dirichlet series counts
effective divisors, hence nonzero integral sections MODULO K-units.
The preceding files proved independently:
  (A) a genuine O_K-unit orbit quotient and injection of chosen
      orbit representatives into the section lattice;
  (B) existence of a genuine Dirichlet unit that balances EVERY
      weighted infinite-place logarithm, with constant depending
      only on K.

This module combines them. Given only the local (linear) metric law

  localLog(u • f,w) = localLog(f,w) + log|u|_w,

it constructs ONE balanced integral section in EACH distinct unit orbit.
It proves:
  * balancing never changes the unit orbit;
  * the balanced selection is INJECTIVE (no duplicate counting);
  * every chosen section satisfies the weighted mean upper bound
    simultaneously at real and complex places;
  * its weighted log mean is unchanged by balancing (true product
    formula, not a new invariant axiom);
  * any convergent nonnegative lattice series bounds the selected
    balanced-orbit series, by injective infinite-sum comparison.

This eliminates arbitrary hUnitBalanced and orbit-count assumptions
from the p.421 finite-class numerical reduction for a genuine
O_K-module of sections.

Still OPEN, and NOT smuggled into the definitions:
  the source integral H^0(X,O(D)) as such a module, its true
  analytic Green local log/L² metrics satisfying the displayed
  local scaling law, the correspondence between effective
  arithmetic divisors modulo orthogonal (-2)-curves and
  these unit orbits, and the fixed-class simple-pole residue.

Unverified Lean WIP, for focused pinned compilation only.
-/

set_option autoImplicit false
noncomputable section
open NumberField NumberField.Units
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

variable {K : Type*} [Field K] [NumberField K]
variable {M : Type*} [AddCommGroup M] [Module (𝓞 K) M]

/-- Use the PREVIOUS geometric Dirichlet-unit theorem to select a
balancing integral unit for any nonzero section, rather than
postulating a balancing function or its bound. -/
noncomputable def arithSectionBalancingUnit
    (localLog : {f : M // f ≠ 0} → InfinitePlace K → ℝ)
    (f : {f : M // f ≠ 0}) : (𝓞 K)ˣ :=
  Classical.choose
    (numberField_exists_weighted_all_place_balancing_unit K (localLog f))

theorem arithSectionBalancingUnit_spec
    (localLog : {f : M // f ≠ 0} → InfinitePlace K → ℝ)
    (f : {f : M // f ≠ 0}) (w : InfinitePlace K) :
    localLog f w +
      Real.log (w ((arithSectionBalancingUnit localLog f) : K)) ≤
      weightedInfiniteLogMean K (localLog f) +
        ((Fintype.card (InfinitePlace K) + 1 : ℕ) : ℝ) *
          numberFieldUnitLogRadius K := by
  exact (Classical.choose_spec
    (numberField_exists_weighted_all_place_balancing_unit
      K (localLog f))) w

/-- ONE chosen unit-balanced section per actual O_K-unit orbit. -/
noncomputable def arithBalancedUnitOrbitRep
    (localLog : {f : M // f ≠ 0} → InfinitePlace K → ℝ)
    (q : arithmeticSectionUnitOrbits (K := K) (M := M)) :
    {f : M // f ≠ 0} :=
  (arithSectionBalancingUnit localLog (arithmeticSectionOrbitRep q)) •
    arithmeticSectionOrbitRep q

/-- Balancing changes the section, but NOT its original quotient
class. The proof is the genuine unit action, not an assumed
representative selection law. -/
theorem arithBalancedUnitOrbitRep_same_orbit
    (localLog : {f : M // f ≠ 0} → InfinitePlace K → ℝ)
    (q : arithmeticSectionUnitOrbits (K := K) (M := M)) :
    (Quotient.mk''
      (arithBalancedUnitOrbitRep localLog q) :
        arithmeticSectionUnitOrbits (K := K) (M := M)) = q := by
  let f := arithmeticSectionOrbitRep q
  let u := arithSectionBalancingUnit localLog f
  have hUnit :
      (Quotient.mk'' (u • f) :
        arithmeticSectionUnitOrbits (K := K) (M := M)) =
      (Quotient.mk'' f :
        arithmeticSectionUnitOrbits (K := K) (M := M)) := by
    apply Quotient.sound
    change u • f ∈ MulAction.orbit ((𝓞 K)ˣ) f
    exact MulAction.mem_orbit f u
  change (Quotient.mk'' (u • f) :
    arithmeticSectionUnitOrbits (K := K) (M := M)) = q
  exact hUnit.trans (Quotient.out_eq q)

/-- Different arithmetic divisor unit classes cannot be counted
twice after choosing and balancing representatives. -/
theorem arithBalancedUnitOrbitRep_injective
    (localLog : {f : M // f ≠ 0} → InfinitePlace K → ℝ) :
    Function.Injective (arithBalancedUnitOrbitRep localLog) := by
  intro q₁ q₂ heq
  have hh := congrArg
    (fun f : {f : M // f ≠ 0} =>
      (Quotient.mk'' f :
        arithmeticSectionUnitOrbits (K := K) (M := M))) heq
  simpa only [
    arithBalancedUnitOrbitRep_same_orbit] using hh

/-- The all-place inequality on the ACTUAL selected integral section,
conditional only on the genuine local metric scaling identity.
The Dirichlet covering/balancing lemma is a proved predecessor. -/
theorem arithBalancedUnitOrbitRep_localLog_upper
    (localLog : {f : M // f ≠ 0} → InfinitePlace K → ℝ)
    (hLocalScale : ∀ (u : (𝓞 K)ˣ)
      (f : {f : M // f ≠ 0}) (w : InfinitePlace K),
      localLog (u • f) w =
        localLog f w + Real.log (w (u : K)))
    (q : arithmeticSectionUnitOrbits (K := K) (M := M))
    (w : InfinitePlace K) :
    localLog (arithBalancedUnitOrbitRep localLog q) w ≤
      weightedInfiniteLogMean K
        (localLog (arithmeticSectionOrbitRep q)) +
      ((Fintype.card (InfinitePlace K) + 1 : ℕ) : ℝ) *
        numberFieldUnitLogRadius K := by
  let f := arithmeticSectionOrbitRep q
  let u := arithSectionBalancingUnit localLog f
  have hh := arithSectionBalancingUnit_spec localLog f w
  change localLog (u • f) w ≤ _
  rw [hLocalScale u f w]
  exact hh

/-- The weighted mean is EXACTLY unchanged when its representative
is balanced by an ACTUAL integral unit. This is the product formula
and the local metric transformation law, not an arbitrary 'height is
unit-invariant' hypothesis. -/
theorem arithBalancedUnitOrbitRep_mean_invariant
    (localLog : {f : M // f ≠ 0} → InfinitePlace K → ℝ)
    (hLocalScale : ∀ (u : (𝓞 K)ˣ)
      (f : {f : M // f ≠ 0}) (w : InfinitePlace K),
      localLog (u • f) w =
        localLog f w + Real.log (w (u : K)))
    (q : arithmeticSectionUnitOrbits (K := K) (M := M)) :
    weightedInfiniteLogMean K
        (localLog (arithBalancedUnitOrbitRep localLog q)) =
      weightedInfiniteLogMean K
        (localLog (arithmeticSectionOrbitRep q)) := by
  let f := arithmeticSectionOrbitRep q
  let u := arithSectionBalancingUnit localLog f
  change weightedInfiniteLogMean K (localLog (u • f)) =
    weightedInfiniteLogMean K (localLog f)
  unfold weightedInfiniteLogMean
  have hMass :
      weightedInfiniteLogMass K (localLog (u • f)) =
        weightedInfiniteLogMass K (localLog f) := by
    convert weightedInfiniteLogMass_unit_invariant
      K (localLog f) u using 1
    congr 1
    funext w
    exact hLocalScale u f w
  rw [hMass]

/-- Arithmetic fixed-class orbit series bounded by the full lattice
series, with BALANCED representatives. The proof derives the
injection of balancing selection, rather than assuming hOrbitBound.
The source Green--Epstein comparison can now be fed to those
representatives individually. -/
theorem arithBalancedOrbit_tsum_le_lattice
    (localLog : {f : M // f ≠ 0} → InfinitePlace K → ℝ)
    (weight : {f : M // f ≠ 0} → ℝ)
    (hNonneg : ∀ f, 0 ≤ weight f)
    (hSummable : Summable weight) :
    Summable (fun q : arithmeticSectionUnitOrbits (K := K) (M := M) =>
      weight (arithBalancedUnitOrbitRep localLog q)) ∧
      (∑' q : arithmeticSectionUnitOrbits (K := K) (M := M),
        weight (arithBalancedUnitOrbitRep localLog q)) ≤
      ∑' f : {f : M // f ≠ 0}, weight f := by
  have hInjective := arithBalancedUnitOrbitRep_injective localLog
  have hs : Summable (fun q :
      arithmeticSectionUnitOrbits (K := K) (M := M) =>
        weight (arithBalancedUnitOrbitRep localLog q)) := by
    simpa only [Function.comp_def] using
      hSummable.comp_injective hInjective
  refine ⟨hs, ?_⟩
  exact Summable.tsum_le_tsum_of_inj
    (arithBalancedUnitOrbitRep localLog) hInjective
    (fun f _ => hNonneg f)
    (fun q => le_rfl) hs hSummable

end ArithCoh.Faltings.Calculus
