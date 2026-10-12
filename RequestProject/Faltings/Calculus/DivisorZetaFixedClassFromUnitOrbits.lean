import RequestProject.Faltings.Calculus.DivisorZetaActualUnitEpstein
import RequestProject.Faltings.Calculus.DivisorZetaFixedClassLattice
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Faltings 1984 p.421: actual fixed-class orbit series CONVERGENCE

The preceding reverse track established:
  * a genuine action of integral K-units on nonzero O_K-sections;
  * a Dirichlet-balanced injection of orbit representatives;
  * the original weighted real/complex place Green-to-Epstein
    term comparison, with no hUnitBalanced or hNormUpper inputs.

The older FixedClassLattice proves summability of the nonzero
discrete Z-lattice norm-power series for s > h⁰/deg L.

THIS module composes them. It does NOT assume convergence of
the unit-quotient series. Instead, the termwise comparison,
injectivity, and pinned Mathlib's inverse-power convergence
produce its summability, an explicit numerical upper bound, and\nwell-definedness of the height on unit orbits from the local metric law.

The remaining mathematical input is a genuine geometric one:
the weighted squared L² norm across infinite places equals
[K:Q] times the square of the chosen real norm on the
original integral section lattice. The module's `hNorm` is
THIS norm identification, not a disguised zeta convergence
assumption. The original H⁰/Cartier-divisor correspondence
and fixed-class meromorphic continuation/positive residue
are also still outstanding.

The result establishes ONLY the right-half-plane of absolute
convergence; it does NOT fabricate the p.421 simple pole.
Source-level Lean WIP, no kernel/CI run.
-/

set_option autoImplicit false
noncomputable section

open NumberField
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

variable {K : Type*} [Field K] [NumberField K]
variable {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]
  (L : Submodule ℤ V) [DiscreteTopology L]
  [Module (𝓞 K) L]

/-- The p.421 analytic output: fixed-class Dirichlet-series
convergence on the quotient by *ACTUAL* O_K units, reduced
to the already proved discrete lattice Epstein estimate.

There is no hOrbitSummable, hEpstein, hNormUpper, or
hUnitBalanced among the theorem's premises. -/
theorem fixedClass_unitOrbitSeries_summable_of_Green
    (localL2Log logGreenMean :
      {f : L // f ≠ 0} → InfinitePlace K → ℝ)
    (d B s r : ℝ) (fieldDegree sectionDim : ℕ)
    (hr : 0 < r) (hField : 0 < fieldDegree)
    (hFieldDegree : fieldDegree = Module.finrank ℚ K)
    (hRank : Module.finrank ℤ L = sectionDim * fieldDegree)
    (hs : (sectionDim : ℝ) / r < s)
    (hGreen : ∀ (f : {f : L // f ≠ 0})
      (w : InfinitePlace K),
      localL2Log f w ≤ logGreenMean f w + d*B)
    (hLocalScale : ∀ (u : (𝓞 K)ˣ)
      (f : {f : L // f ≠ 0}) (w : InfinitePlace K),
      localL2Log (u • f) w =
        localL2Log f w + Real.log (w (u : K)))
    (hGreenScale : ∀ (u : (𝓞 K)ˣ)
      (f : {f : L // f ≠ 0}) (w : InfinitePlace K),
      logGreenMean (u • f) w =
        logGreenMean f w + Real.log (w (u : K)))
    (hNorm : ∀ f : {f : L // f ≠ 0},
      arithmeticWeightedL2Square localL2Log f /
          (Module.finrank ℚ K : ℝ) = ‖f.val‖^2) :
    (∀ f : {f : L // f ≠ 0},
      weightedInfiniteLogMass K
        (logGreenMean (arithmeticSectionOrbitRep
          (Quotient.mk'' f :
            arithmeticSectionUnitOrbits (K := K) (M := L)))) =
      weightedInfiniteLogMass K (logGreenMean f)) ∧
    Summable (fun q : arithmeticSectionUnitOrbits
          (K := K) (M := L) =>
      Real.exp (-(s*r) *
        weightedInfiniteLogMass K
          (logGreenMean (arithmeticSectionOrbitRep q)))) ∧
      (∑' q : arithmeticSectionUnitOrbits (K := K) (M := L),
        Real.exp (-(s*r)*
          weightedInfiniteLogMass K
            (logGreenMean (arithmeticSectionOrbitRep q)))) ≤
      Real.exp (s*r*(Module.finrank ℚ K : ℝ)*
        (d*B+
          ((Fintype.card (InfinitePlace K) + 1 : ℕ) : ℝ)*
            numberFieldUnitLogRadius K)) *
        (∑' f : {f : L // f ≠ 0},
          ‖f.val‖^(-(s*r*(Module.finrank ℚ K : ℝ)))) := by
  let k : ℝ := (Module.finrank ℚ K : ℝ)
  let C : ℝ := d*B+
    ((Fintype.card (InfinitePlace K) + 1 : ℕ) : ℝ)*
      numberFieldUnitLogRadius K
  let scalar : ℝ := Real.exp (s*r*k*C)
  let exponent : ℝ := -(s*r*k)
  let balanced := arithBalancedUnitOrbitRep
    (K := K) (M := L) localL2Log
  let wLattice : {f : L // f ≠ 0} → ℝ :=
    fun f => scalar * ‖f.val‖^exponent
  let wOrbit : arithmeticSectionUnitOrbits (K := K) (M := L) → ℝ :=
    fun q => Real.exp (-(s*r)*
      weightedInfiniteLogMass K
        (logGreenMean (arithmeticSectionOrbitRep q)))
  have hk : 0 < k := by
    dsimp [k]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  have hsNonneg : 0 ≤ s := by
    have hzero : 0 ≤ (sectionDim : ℝ)/r :=
      div_nonneg (Nat.cast_nonneg _) hr.le
    exact (hzero.trans_lt hs).le
  have hFullLattice : Summable (fun f : {f : L // f ≠ 0} =>
      ‖f.val‖^exponent) := by
    have h := fixedClassSectionLattice_summable
      L s r fieldDegree sectionDim hr hField hRank hs
    rw [hFieldDegree] at h
    simpa only [exponent, k] using h
  have hFull : Summable wLattice :=
    hFullLattice.mul_left scalar
  have hinj : Function.Injective balanced :=
    arithBalancedUnitOrbitRep_injective localL2Log
  have hBalancedSummable : Summable (fun q => wLattice (balanced q)) := by
    simpa only [Function.comp_def] using
      hFull.comp_injective hinj
  have hTerm (q : arithmeticSectionUnitOrbits (K := K) (M := L)) :
      wOrbit q ≤ wLattice (balanced q) := by
    have hEpstein :=
      arithmeticUnitOrbit_Epstein_term_of_Green
        localL2Log logGreenMean d B s r hsNonneg hr.le
        hGreen hLocalScale q
    let f := balanced q
    have hSq : arithmeticWeightedL2Square localL2Log f/k =
        ‖f.val‖^2 := hNorm f
    have hPower :
        (‖f.val‖^2)^(-(s*r*k/2)) =
          ‖f.val‖^exponent := by
      calc
        (‖f.val‖^2)^(-(s*r*k/2)) =
          (‖f.val‖^(2:ℝ))^(-(s*r*k/2)) := by
            exact congrArg (fun x : ℝ => x ^ (-(s*r*k/2)))
              (Real.rpow_natCast ‖f.val‖ 2).symm
        _ = ‖f.val‖^((2:ℝ)*(-(s*r*k/2))) :=
          (Real.rpow_mul (norm_nonneg _) _ _).symm
        _ = ‖f.val‖^exponent := by
          congr 1
          dsimp [exponent]
          ring
    dsimp [wOrbit,wLattice,scalar]
    rw [hSq, hPower] at hEpstein
    simpa only [k,C,balanced,exponent] using hEpstein
  have hSummableOrbit : Summable wOrbit :=
    hBalancedSummable.of_nonneg_of_le
      (fun q => (Real.exp_pos _).le) hTerm
  have hOrbitLeChosen :
      (∑' q, wOrbit q) ≤
        (∑' q, wLattice (balanced q)) :=
    hSummableOrbit.tsum_le_tsum hTerm hBalancedSummable
  have hChosenLeFull :
      (∑' q, wLattice (balanced q)) ≤
        (∑' f, wLattice f) := by
    exact Summable.tsum_le_tsum_of_inj balanced hinj
      (fun f _ => mul_nonneg (Real.exp_pos _).le
        (Real.rpow_nonneg (norm_nonneg _) _))
      (fun _ => le_rfl) hBalancedSummable hFull
  refine ⟨?_, ?_, ?_⟩
  · intro f
    exact arithmetic_fixed_class_log_height_well_defined
      logGreenMean hGreenScale f
  · exact hSummableOrbit
  · change (∑' q, wOrbit q) ≤ _
    calc
      _ ≤ ∑' q, wLattice (balanced q) := hOrbitLeChosen
      _ ≤ ∑' f, wLattice f := hChosenLeFull
      _ = scalar * ∑' f : {f : L // f ≠ 0}, ‖f.val‖^exponent := by
        dsimp [wLattice]
        rw [tsum_mul_left]
      _ = _ := by
        dsimp [scalar,k,C,exponent]

end ArithCoh.Faltings.Calculus
