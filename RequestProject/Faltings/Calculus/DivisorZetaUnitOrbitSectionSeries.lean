module

public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Data.Quot
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# Faltings 1984 p.420–421: the ACTUAL O_K-unit quotient of sections

A fixed divisor class is counted by nonzero integral sections modulo
multiplication by the ACTUAL number-field unit group (O_K)^×.
The earlier lattice-series bound was over ALL nonzero sections.
An orbit-class injection into a set of chosen representatives is
necessary to compare the original series with the lattice series.

This module does the counting step on a real O_K-module, with NO
abstract "representative count" or desired zeta inequality assumed:
* each genuine integral unit acts invertibly on nonzero sections;
* the orbit set is Mathlib's actual MulAction.orbitRel quotient;
* Quotient.out selects ONE section per orbit, and is injective;
* the orbit sum of nonnegative weights is bounded by the FULL
  section sum (and is summable if the latter is);
* unit-invariant section weights descend to the orbit quotient,
  so this choice does not alter the arithmetic divisor weight.

The geometric precondition which remains outside this module is:
for the source arithmetic curve, two nonzero sections represent the
SAME effective divisor (after removal of perpendicular (-2)-components)
if and only if they differ by an integral unit. Faltings asserts this
in the fixed-class discussion; it needs the actual horizontal Cartier
divisor, vertical normalization, and principal-divisor/product-formula
producer. We do NOT assume it here or pretend a module alone proves it.

The code is not yet checked by the pinned Lean kernel.
-/

set_option autoImplicit false
noncomputable section

open NumberField
namespace ArithCoh.Faltings.Calculus

variable {K : Type*} [Field K] [NumberField K]
variable {M : Type*} [AddCommGroup M] [Module (𝓞 K) M]

private theorem arithmetic_unit_smul_nonzero
    (u : (𝓞 K)ˣ) {f : M} (hf : f ≠ 0) :
    u • f ≠ 0 := by
  intro hZero
  have h := congrArg (fun x : M => u⁻¹ • x) hZero
  have hFZero : f = 0 := by
    simpa only [inv_smul_smul, smul_zero] using h
  exact hf hFZero

/-- The genuine units of the number-field integer ring act on
nonzero integral sections without ever leaving that subtype. -/
instance arithmeticNonzeroSectionUnitAction : MulAction ((𝓞 K)ˣ) {f : M // f ≠ 0} where
  smul u f := ⟨u • f.val, arithmetic_unit_smul_nonzero u f.property⟩
  one_smul f := Subtype.ext (one_smul _ f.val)
  mul_smul u v f := Subtype.ext (mul_smul u v f.val)

/-- The actual O_K-unit orbit quotient of NONZERO sections. -/
abbrev arithmeticSectionUnitOrbits :
    Type _ :=
  MulAction.orbitRel.Quotient ((𝓞 K)ˣ) {f : M // f ≠ 0}

/-- Canonical-by-choice representative of each arithmetic section orbit.
No separate choice-function or injection hypothesis is introduced. -/
noncomputable def arithmeticSectionOrbitRep
    (q : arithmeticSectionUnitOrbits (K := K) (M := M)) :
    {f : M // f ≠ 0} := Quotient.out q

/-- Two different section orbits never choose the same section. -/
theorem arithmeticSectionOrbitRep_injective :
    Function.Injective
      (arithmeticSectionOrbitRep (K := K) (M := M)) :=
  Quotient.out_injective

/-- Every chosen orbit representative is really in the same
multiplicative unit orbit as its original nonzero section. -/
theorem arithmeticSectionOrbitRep_related
    (f : {f : M // f ≠ 0}) :
    ∃ u : (𝓞 K)ˣ,
      arithmeticSectionOrbitRep
        (Quotient.mk'' f :
          arithmeticSectionUnitOrbits (K := K) (M := M)) = u • f := by
  have h := (Quotient.mk_out
    (s := MulAction.orbitRel ((𝓞 K)ˣ) {f : M // f ≠ 0}) f)
  change ∃ u : (𝓞 K)ˣ,
    u • f = arithmeticSectionOrbitRep
      (Quotient.mk'' f :
        arithmeticSectionUnitOrbits (K := K) (M := M)) at h
  obtain ⟨u, hu⟩ := h
  exact ⟨u, hu.symm⟩

/-- Arithmetic logarithmic heights which are unchanged by actual
unit multiplication are well-defined on the genuine quotient.
The geometric local metric/product-formula invariance is established
separately in DivisorZetaWeightedUnitBalance. -/
theorem arithmeticSectionOrbit_weight_independent
    (weight : {f : M // f ≠ 0} → ℝ)
    (hInvariant : ∀ (u : (𝓞 K)ˣ) f, weight (u • f) = weight f)
    (f : {f : M // f ≠ 0}) :
    weight (arithmeticSectionOrbitRep
      (Quotient.mk'' f :
        arithmeticSectionUnitOrbits (K := K) (M := M))) = weight f := by
  obtain ⟨u, hu⟩ := arithmeticSectionOrbitRep_related (K := K) f
  rw [hu]
  exact hInvariant u f

/-- THE p.421 actual-unit ORBIT-TO-LATTICE summability comparison.

It is not supplied with a hypothetical hOrbitBound; the inequality
is derived from the injectivity of Quotient.out and nonnegativity of
the summands via Mathlib's injection comparison for infinite sums.
The full lattice summability will be supplied from the existing
ZLattice inverse-power theorem and Green/Dirichlet comparison. -/
theorem arithmeticSectionUnitOrbit_tsum_le_nonzero_sections
    (weight : {f : M // f ≠ 0} → ℝ)
    (hNonneg : ∀ f, 0 ≤ weight f)
    (hFullSummable : Summable weight) :
    Summable (fun q : arithmeticSectionUnitOrbits (K := K) (M := M) =>
      weight (arithmeticSectionOrbitRep q)) ∧
      (∑' q : arithmeticSectionUnitOrbits (K := K) (M := M),
        weight (arithmeticSectionOrbitRep q)) ≤
      (∑' f : {f : M // f ≠ 0}, weight f) := by
  let rep := arithmeticSectionOrbitRep (K := K) (M := M)
  have hInjective : Function.Injective rep :=
    arithmeticSectionOrbitRep_injective
  have hSummable : Summable (fun q :
      arithmeticSectionUnitOrbits (K := K) (M := M) => weight (rep q)) := by
    simpa only [Function.comp_def] using
      hFullSummable.comp_injective hInjective
  refine ⟨hSummable, ?_⟩
  exact Summable.tsum_le_tsum_of_inj rep hInjective
    (fun f _ => hNonneg f)
    (fun _ => le_rfl) hSummable hFullSummable

/-- A direct fixed-class EXPONENTIAL divisor weight comparison.
The original `lambda` must be established from the source
archimedean integral and proved unit-invariant by the weighted
number-field product formula; no unit counting factor appears. -/
theorem arithmeticSectionUnitOrbit_expSeries_le
    (lambda : {f : M // f ≠ 0} → ℝ) (s r : ℝ)
    (hFull : Summable (fun f : {f : M // f ≠ 0} =>
      Real.exp (-(s*r)*lambda f))) :
    (∑' q : arithmeticSectionUnitOrbits (K := K) (M := M),
      Real.exp (-(s*r)*lambda
        (arithmeticSectionOrbitRep q))) ≤
      (∑' f : {f : M // f ≠ 0},
        Real.exp (-(s*r)*lambda f)) := by
  exact (arithmeticSectionUnitOrbit_tsum_le_nonzero_sections
    (fun f : {f : M // f ≠ 0} =>
      Real.exp (-(s*r)*lambda f))
    (fun _ => (Real.exp_pos _).le) hFull).2

end ArithCoh.Faltings.Calculus
