module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Algebra.Group.Action.Units
public import Mathlib.Tactic

@[expose] public section

/-!
# Faltings 1984 p.420–421: why units MUST be quotiented BEFORE Poisson

A crucial obstruction to simply applying a full-lattice Epstein
residue to the original Green zeta is that the Green arithmetic
height of a section is invariant under O_K^×, by the true
number-field product formula (WeightedUnitBalance).

If the number-field unit group has positive rank, an orbit of a
nonzero torsion-free integral section is INFINITE. Therefore the
sum of any POSITIVE unit-invariant weight over the full,
UNQUOTIENTED section lattice is ∞. It is not an Epstein zeta
with a simple finite pole. One must FIRST quotient by units
(or work on an actual reduced fundamental domain), and only
then use theta/Poisson/Mellin analysis on the appropriate space.

This module proves that obstruction from an honest infinite group
action and, separately, derives injectivity of a unit orbit from
torsion-freeness of a single nonzero vector. The sum divergence
is a CONCLUSION, not an assumption of an infinite series.

Attaching the result to (O_K)^× for unit-rank >0 requires the
pinned Dirichlet unit group rank theorem. For Q or imaginary
quadratic K (finite unit group), this obstruction does not occur
and the rank-one zeta test is legitimate after dividing by
the appropriate finite orbit size.

WIP pending narrow pinned Lean verification.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators ENNReal

namespace ArithCoh.Faltings.Calculus

/-- If an infinite group acts with an injectively parametrized
orbit and a positive weight is constant along that orbit, its
unquotiented full sum MUST diverge. This is not a new
summability assumption. -/
theorem full_lattice_unit_invariant_weight_diverges
    {G X : Type*} [Group G] [Infinite G] [MulAction G X]
    (w : X → ℝ≥0∞) (x : X)
    (hFree : Function.Injective (fun u : G => u • x))
    (hInv : ∀ u : G, w (u • x) = w x)
    (hw : w x ≠ 0) :
    (∑' y : X, w y) = ∞ := by
  have hOrbit :
      (∑' u : G, w (u • x)) = ∞ := by
    simp_rw [hInv]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hw
  have hLe : (∑' u : G, w (u • x)) ≤
      ∑' y : X, w y :=
    ENNReal.tsum_comp_le_tsum_of_injective hFree w
  apply top_unique
  calc
    (⊤ : ℝ≥0∞) = ∑' u : G, w (u • x) := hOrbit.symm
    _ ≤ ∑' y : X, w y := hLe

/-- A nonzero torsion-free R-module vector has FREE orbit under
the genuine unit group R^×. It follows by cancelling the
nonzero section after subtracting two unit multiples; it is not
given as an arbitrary orbit-injectivity hypothesis. -/
theorem torsionFree_unit_orbit_injective
    {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M]
    (f : M) (hf : f ≠ 0)
    (hFaithfulAt : ∀ a : R, a • f = 0 → a = 0) :
    Function.Injective
      (fun u : Rˣ => (u : R) • f) := by
  intro u v h
  have hSub : ((u : R) - (v : R)) • f = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact h
  have hZero := hFaithfulAt _ hSub
  apply Units.ext
  exact sub_eq_zero.mp hZero

end ArithCoh.Faltings.Calculus
