module

public import RequestProject.Faltings.Calculus.DivisorZetaFullLatticeUnitDivergence
public import RequestProject.Faltings.Calculus.DivisorZetaActualUnitEpstein
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

@[expose] public section

/-!
# Faltings 1984 §8 p.421: actual infinite K-unit orbit obstruction

This specializes the previous infinite-group divergence theorem to
the GENUINE unit group (O_K)^× of a number field whose Dirichlet unit
rank is positive. Infinite unit rank is not an artificial hypothesis:
it is derived from Mathlib's *proved* free Z-module equivalence
for the Dirichlet log lattice and rank formula.

Given any nonzero torsion-free integral section f, the action of
(O_K)^× on f is free. The arithmetic Green logarithmic height is
unchanged by a unit when its local metric has the original
multiplicative scaling law; this invariance was already DERIVED
from the number-field product formula in ActualUnitEpstein.

Thus a positive Green exponential weight counted over ALL nonzero
integral sections has infinite sum, since its one unit orbit is
infinite and contributes the same strictly positive weight.

The conclusion is the exact analytic obstruction to applying
the unquotiented lattice Epstein residue to Faltings's fixed-class
unit-quotient series. For unit rank zero (e.g. Q and imaginary
quadratic fields), this argument does not apply; units form a
finite group and the orbit-size normalization is a separate issue.

The original geometric fact that the H^0 integral section module is
torsion-free at f remains to be obtained from flatness of the model.
Lean compiler/kernel verification is pending.
-/

set_option autoImplicit false
noncomputable section

open NumberField NumberField.Units
open scoped BigOperators ENNReal

namespace ArithCoh.Faltings.Calculus

/-- Positive Dirichlet unit rank forces the ACTUAL ring-of-integers
unit group to be infinite, using the existing Mathlib freeness and
unit-rank calculation; no custom 'infinite unit' axiom. -/
theorem numberField_units_infinite_of_positive_rank
    (K : Type*) [Field K] [NumberField K]
    (hrank : 0 < Units.rank K) : Infinite ((𝓞 K)ˣ) := by
  have hQrank : 0 < Module.finrank ℤ
      (Additive ((𝓞 K)ˣ ⧸ Units.torsion K)) := by
    rw [NumberField.Units.rank_modTorsion]
    exact hrank
  haveI : Nontrivial (Additive ((𝓞 K)ˣ ⧸ Units.torsion K)) :=
    Module.nontrivial_of_finrank_pos hQrank
  haveI : Infinite (Additive ((𝓞 K)ˣ ⧸ Units.torsion K)) :=
    Module.Free.infinite ℤ (Additive ((𝓞 K)ˣ ⧸ Units.torsion K))
  haveI : Infinite ((𝓞 K)ˣ ⧸ Units.torsion K) := Infinite.of_surjective
    (fun q : Additive ((𝓞 K)ˣ ⧸ Units.torsion K) => Additive.toMul q)
    (fun q : (𝓞 K)ˣ ⧸ Units.torsion K => ⟨Additive.ofMul q, rfl⟩)
  exact Infinite.of_surjective
    (fun u : (𝓞 K)ˣ => (QuotientGroup.mk u : (𝓞 K)ˣ ⧸ Units.torsion K))
    QuotientGroup.mk_surjective

/-- If the original H^0 lattice is torsion-free at a nonzero section,
then its actual number-field integral-unit orbit is infinite and
every weight invariant under the true Green scaling gives a
DIVERGENT UNQUOTIENTED series. This is a derived result, not a
hypothesis that the series diverges. -/
theorem originalUnitInvariantGreen_fullSectionSeries_diverges
    {K : Type*} [Field K] [NumberField K]
    {M : Type*} [AddCommGroup M] [Module (𝓞 K) M]
    (hrank : 0 < Units.rank K)
    (f : {x : M // x ≠ 0})
    (hTorsionFreeAt : ∀ a : (𝓞 K),
      a • (f.val : M) = 0 → a = 0)
    (localGreen : {x : M // x ≠ 0} → InfinitePlace K → ℝ)
    (hLocalScale : ∀ (u : (𝓞 K)ˣ)
      (x : {x : M // x ≠ 0}) (w : InfinitePlace K),
      localGreen (u • x) w =
        localGreen x w + Real.log (w (u : K)))
    (s r : ℝ) :
    (∑' x : {x : M // x ≠ 0},
      ENNReal.ofReal (Real.exp (-(s*r) *
        weightedInfiniteLogMass K (localGreen x)))) = ⊤ := by
  letI : Infinite ((𝓞 K)ˣ) :=
    numberField_units_infinite_of_positive_rank K hrank
  let w : {x : M // x ≠ 0} → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (Real.exp (-(s*r)*
      weightedInfiniteLogMass K (localGreen x)))
  have hFree : Function.Injective
      (fun u : (𝓞 K)ˣ => u • f) := by
    intro u v h
    exact (torsionFree_unit_orbit_injective f.val f.property
      hTorsionFreeAt) (congrArg Subtype.val h)
  have hWeight (u : (𝓞 K)ˣ) :
      w (u • f) = w f := by
    dsimp [w]
    rw [arithmetic_section_unit_log_mass_invariant
      localGreen hLocalScale u f]
  have hWeightPos : w f ≠ 0 := by
    dsimp [w]
    exact ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
  exact full_lattice_unit_invariant_weight_diverges
    w f hFree hWeight hWeightPos

end ArithCoh.Faltings.Calculus
