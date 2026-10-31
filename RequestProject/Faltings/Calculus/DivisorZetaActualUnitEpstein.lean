module

public import RequestProject.Faltings.Calculus.DivisorZetaBalancedUnitOrbits
public import RequestProject.Faltings.Calculus.DivisorZetaUnitBalancedL2
public import RequestProject.Faltings.Calculus.DivisorZetaGreenEpsteinComparison
public import Mathlib.Tactic

@[expose] public section

/-!
# Faltings 1984 p.421: Green/Epstein comparison with ACTUAL K-units

The old arithmeticDivisorTerm_le_balancedEpstein theorem had an
abstract norm upper bound premise
  S <= k * exp(2*(lambda/k + C)).
The old archimedeanL2_units_balanced_upper had an abstract balancing
array. They are NOW COMPOSED with a Dirichlet unit constructed from
the ACTUAL O_K-unit log lattice, at ALL real/complex infinite places.

For any integral section f from an honest O_K-module, define its
weighted squared archimedean L² norm
  S(f)=sum_w mult(w) exp(2*logL2(f,w)).
The source Green bound, local section-metric covariance under units,
and Dirichlet's theorem produce ONE representative f_bal in every
integral unit orbit satisfying

  S(f_bal) <= k exp(2*(lambda(f)/k+dB+R_K)),
  k=[K:Q], lambda(f)=sum_w mult(w) logGreenMean(f,w).

The next theorem DERIVES the exact source Epstein majorant with
exponent -s*r*k/2. No hypothetical unit balance and no hNormUpper
remain among its premises.

The premises that are genuinely geometric are only:
* H^0(X,O(D)) as a module of original integral sections;
* local L² metric logarithms and their multiplicative-unit covariance;
* the original Green-product estimate logL2 <= logGreenMean+dB.

The divisor/unit-orbit correspondence, exceptional (-2)-components,
fixed-class pole and original class-summation geometry are still open.
Source-level WIP: no Lean compiler/kernel verification performed.
-/

set_option autoImplicit false
noncomputable section
open NumberField NumberField.Units
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

variable {K : Type*} [Field K] [NumberField K]
variable {M : Type*} [AddCommGroup M] [Module (𝓞 K) M]

/-- The actual real/complex-weighted global squared section norm;
no free Euclidean-norm proxy is introduced. -/
noncomputable def arithmeticWeightedL2Square
    (localL2Log : {f : M // f ≠ 0} → InfinitePlace K → ℝ)
    (f : {f : M // f ≠ 0}) : ℝ :=
  ∑ w : InfinitePlace K,
    (w.mult : ℝ)*Real.exp (2*localL2Log f w)

/-- Every nonzero section has a strictly positive weighted L²
square, since all infinite-place weights and exponentials are
positive. Number fields have at least one infinite place. -/
theorem arithmeticWeightedL2Square_pos
    (localL2Log : {f : M // f ≠ 0} → InfinitePlace K → ℝ)
    (f : {f : M // f ≠ 0}) :
    0 < arithmeticWeightedL2Square localL2Log f := by
  unfold arithmeticWeightedL2Square
  apply Finset.sum_pos
  · intro w _
    exact mul_pos
      (Nat.cast_pos.mpr InfinitePlace.mult_pos)
      (Real.exp_pos _)
  · exact Finset.univ_nonempty

/-- The original K-degree equals the sum of the real/complex
infinite-place multiplicities. -/
private theorem arithmeticPlaceMultiplicitySum :
    (∑ w : InfinitePlace K, (w.mult : ℝ)) =
      (Module.finrank ℚ K : ℝ) := by
  exact_mod_cast InfinitePlace.sum_mult_eq (K := K)

/-- The earlier weighted Dirichlet theorem now DIRECTLY discharges
the hUnitBalanced premise of archimedeanL2_units_balanced_upper.
The original integral section f is the chosen unbalanced orbit rep;
the output is the weighted L² norm of its selected balanced rep.
No upper bound for a whole zeta series is assumed. -/
theorem arithmeticBalancedOrbit_L2sq_upper_of_Green
    (localL2Log logGreenMean :
      {f : M // f ≠ 0} → InfinitePlace K → ℝ)
    (d B : ℝ)
    (hGreen : ∀ (f : {f : M // f ≠ 0})
      (w : InfinitePlace K),
      localL2Log f w ≤ logGreenMean f w + d*B)
    (hLocalScale : ∀ (u : (𝓞 K)ˣ)
      (f : {f : M // f ≠ 0}) (w : InfinitePlace K),
      localL2Log (u • f) w =
        localL2Log f w + Real.log (w (u : K)))
    (q : arithmeticSectionUnitOrbits (K := K) (M := M)) :
    arithmeticWeightedL2Square localL2Log
        (arithBalancedUnitOrbitRep localL2Log q) ≤
      (Module.finrank ℚ K : ℝ) *
        Real.exp (2*(
          weightedInfiniteLogMass K
            (logGreenMean (arithmeticSectionOrbitRep q)) /
              (Module.finrank ℚ K : ℝ)
          + d*B +
            ((Fintype.card (InfinitePlace K) + 1 : ℕ) : ℝ) *
              numberFieldUnitLogRadius K)) := by
  classical
  let k : ℝ := (Module.finrank ℚ K : ℝ)
  let R : ℝ :=
    ((Fintype.card (InfinitePlace K) + 1 : ℕ) : ℝ) *
      numberFieldUnitLogRadius K
  let f := arithmeticSectionOrbitRep q
  let u := arithSectionBalancingUnit localL2Log f
  have hk : 0 < k := by
    dsimp [k]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  let epsilon : InfinitePlace K → ℝ := fun w => (w.mult : ℝ)
  have heps : ∀ w : InfinitePlace K, 0 ≤ epsilon w :=
    fun w => Nat.cast_nonneg _
  have hepsSum : (∑ w : InfinitePlace K, epsilon w) = k :=
    arithmeticPlaceMultiplicitySum (K := K)
  let a : InfinitePlace K → ℝ := localL2Log f
  let c : InfinitePlace K → ℝ := logGreenMean f
  let unitLog : InfinitePlace K → ℝ :=
    fun w => Real.log (w (u : K))
  have hLocalUpper : ∀ w, a w ≤ c w + d*B :=
    fun w => hGreen f w
  have hUnitBalanced : ∀ w : InfinitePlace K,
      a w + unitLog w ≤
        (∑ v : InfinitePlace K, epsilon v*a v)/k + R := by
    intro w
    have h := arithSectionBalancingUnit_spec localL2Log f w
    simpa only [a, unitLog, epsilon, R,
      weightedInfiniteLogMean, weightedInfiniteLogMass, k] using h
  have hEstimate := archimedeanL2_units_balanced_upper
    epsilon c a unitLog k d B R hk heps hepsSum
    hLocalUpper hUnitBalanced
  have hOriginal :
      arithmeticWeightedL2Square localL2Log (u • f) =
      ∑ w : InfinitePlace K, epsilon w *
        Real.exp (2*(a w + unitLog w)) := by
    unfold arithmeticWeightedL2Square
    apply Finset.sum_congr rfl
    intro w _
    congr 1
    congr 1
    exact congrArg (fun z => 2*z) (hLocalScale u f w)
  change arithmeticWeightedL2Square localL2Log (u • f) ≤
    k*Real.exp (2*(weightedInfiniteLogMass K c/k+d*B+R))
  rw [hOriginal]
  simpa only [weightedInfiniteLogMass, epsilon, c] using hEstimate

/-- Multiplicativity of the true local section norm under an integral
K-unit forces the GLOBAL weighted logarithmic height to be invariant,
using the number-field product formula. Neither a divisor-series
invariance premise nor an abstract unit cocycle is assumed. -/
theorem arithmetic_section_unit_log_mass_invariant
    (localLog : {f : M // f ≠ 0} → InfinitePlace K → ℝ)
    (hLocalScale : ∀ (u : (𝓞 K)ˣ)
      (f : {f : M // f ≠ 0}) (w : InfinitePlace K),
      localLog (u • f) w =
        localLog f w + Real.log (w (u : K)))
    (u : (𝓞 K)ˣ) (f : {f : M // f ≠ 0}) :
    weightedInfiniteLogMass K (localLog (u • f)) =
      weightedInfiniteLogMass K (localLog f) := by
  have hUnit :=
    weightedInfiniteLogMass_unit_invariant K (localLog f) u
  convert hUnit using 1
  congr 1
  funext w
  exact hLocalScale u f w

/-- The arithmetic logarithmic divisor weight, expressed as the
weighted mean of original local Green norms, is INDEPENDENT of the
chosen section representative of its actual integral-unit orbit.

This discharges the previous hInvariant premise by the ORIGINAL
number-field product formula and local metric covariance. The
remaining quotient-to-effective-divisor identification is geometric. -/
theorem arithmetic_fixed_class_log_height_well_defined
    (localLog : {f : M // f ≠ 0} → InfinitePlace K → ℝ)
    (hLocalScale : ∀ (u : (𝓞 K)ˣ)
      (f : {f : M // f ≠ 0}) (w : InfinitePlace K),
      localLog (u • f) w =
        localLog f w + Real.log (w (u : K)))
    (f : {f : M // f ≠ 0}) :
    weightedInfiniteLogMass K
      (localLog (arithmeticSectionOrbitRep
        (Quotient.mk'' f :
          arithmeticSectionUnitOrbits (K := K) (M := M)))) =
    weightedInfiniteLogMass K (localLog f) := by
  apply arithmeticSectionOrbit_weight_independent
    (weight := fun z : {f : M // f ≠ 0} =>
      weightedInfiniteLogMass K (localLog z))
  intro u z
  exact arithmetic_section_unit_log_mass_invariant
    localLog hLocalScale u z


/-- Faltings's exact p.421 arithmetic-divisor/Epstein comparison
with no unit-balancing or norm-upper hypothesis: both have been
DERIVED from the existing Green-product estimate and the actual
Dirichlet-unit covering theorem. The unit orbit is not replaced
by an arbitrary finite collection of representatives. -/
theorem arithmeticUnitOrbit_Epstein_term_of_Green
    (localL2Log logGreenMean :
      {f : M // f ≠ 0} → InfinitePlace K → ℝ)
    (d B s r : ℝ)
    (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hGreen : ∀ (f : {f : M // f ≠ 0})
      (w : InfinitePlace K),
      localL2Log f w ≤ logGreenMean f w + d*B)
    (hLocalScale : ∀ (u : (𝓞 K)ˣ)
      (f : {f : M // f ≠ 0}) (w : InfinitePlace K),
      localL2Log (u • f) w =
        localL2Log f w + Real.log (w (u : K)))
    (q : arithmeticSectionUnitOrbits (K := K) (M := M)) :
    Real.exp (-(s*r)*
      weightedInfiniteLogMass K
        (logGreenMean (arithmeticSectionOrbitRep q))) ≤
      Real.exp ((s*r)*(Module.finrank ℚ K : ℝ)*
        (d*B+
          ((Fintype.card (InfinitePlace K) + 1 : ℕ) : ℝ)*
            numberFieldUnitLogRadius K)) *
      (arithmeticWeightedL2Square localL2Log
        (arithBalancedUnitOrbitRep localL2Log q) /
          (Module.finrank ℚ K : ℝ)) ^
        (-(s*r*(Module.finrank ℚ K : ℝ)/2)) := by
  let k : ℝ := (Module.finrank ℚ K : ℝ)
  let C : ℝ := d*B+
    ((Fintype.card (InfinitePlace K) + 1 : ℕ) : ℝ)*
      numberFieldUnitLogRadius K
  let lambda : ℝ :=
    weightedInfiniteLogMass K
      (logGreenMean (arithmeticSectionOrbitRep q))
  let S : ℝ := arithmeticWeightedL2Square localL2Log
    (arithBalancedUnitOrbitRep localL2Log q)
  have hk : 0 < k := by
    dsimp [k]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  have hS : 0 < S :=
    arithmeticWeightedL2Square_pos
      localL2Log (arithBalancedUnitOrbitRep localL2Log q)
  have hUpper : S ≤ k * Real.exp (2*(lambda/k+C)) := by
    dsimp [S,k,lambda,C]
    have hh := arithmeticBalancedOrbit_L2sq_upper_of_Green
      localL2Log logGreenMean d B hGreen hLocalScale q
    simpa only [add_assoc] using hh
  exact arithmeticDivisorTerm_le_balancedEpstein
    s r k lambda C S hs hr hk hS hUpper

end ArithCoh.Faltings.Calculus
