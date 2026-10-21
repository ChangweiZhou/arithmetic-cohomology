module

public import RequestProject.Faltings.ActualArithmeticChiBoundaryIndex
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Actual all-rank torsion determinant and Haar-volume compatibility

This is the finite-index part of the cohomology determinant comparison, for
the actual differential d. It has no supplied lattice-index, determinant,
covolume, or RR identity. Both embedded lattices are the literal images
defined in `ActualArithmeticChiBoundaryIndex`.

The remaining bridge is not hidden here: the actual integral cochain
determinant must be compared with the determinant of H⁰ and H¹/torsion by
the canonical generic-fibre cohomology determinant map. Its Haar identity,
including the number-field rank/discriminant normalization, is not asserted
by this file. The theorems below supply its actual torsion factor in every
rank, rather than a rank-one regression.

The exact eleven-module official Lean 4.28 `ZLattice.Covolume` dependency
closure is restored in the bounded RR-local import view. Source-bound check
status for this file is recorded separately, not asserted by this comment.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.Faltings.ActualRR

variable {R P0 P1 : Type*} [CommRing R]
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  (d : P0 →ₗ[R] P1)

/-- The determinant of the actual boundary inclusion, with no differential
or torsion terms discarded. The two bases have the same finite index type
because the actual boundary inclusion has finite index. -/
theorem actualBoundary_det_eq_torsion
    [Module.Free ℤ (saturatedBoundaries d)]
    [Module.Finite ℤ (saturatedBoundaries d)]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (bS : Module.Basis ι ℤ (saturatedBoundaries d))
    (bB : Module.Basis ι ℤ (integralBoundarySublattice d)) :
    (bS.det (fun i => (bB i : saturatedBoundaries d))).natAbs =
      Nat.card (integralH1Torsion d) := by
  exact (Submodule.natAbs_det_basis_change bS (integralBoundarySublattice d) bB).trans
    (Nat.card_congr (integralBoundaryQuotientEquivTorsion d).toEquiv)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (j : saturatedBoundaries d →ₗ[ℤ] E)
  [DiscreteTopology (embeddedBoundaries d j)] [IsZLattice ℝ (embeddedBoundaries d j)]
  [DiscreteTopology (embeddedSaturatedBoundaries d j)]
  [IsZLattice ℝ (embeddedSaturatedBoundaries d j)]

/-- General Haar compatibility for the actual H¹ torsion carrier.
The standard lattice theorem is applied to actual images, not to arbitrary
lattices endowed with a proposed cardinality equality. -/
theorem actualBoundary_covolume_ratio (hj : Function.Injective j) :
    ZLattice.covolume (embeddedBoundaries d j) /
      ZLattice.covolume (embeddedSaturatedBoundaries d j) =
        (Nat.card (integralH1Torsion d) : ℝ) := by
  rw [ZLattice.covolume_div_covolume_eq_relIndex' _ _ (embeddedBoundaries_le d j),
    embeddedBoundary_relIndex d j hj]

theorem actualBoundary_covolume_mul_torsion (hj : Function.Injective j) :
    ZLattice.covolume (embeddedBoundaries d j) =
      (Nat.card (integralH1Torsion d) : ℝ) *
        ZLattice.covolume (embeddedSaturatedBoundaries d j) := by
  exact (div_eq_iff (ZLattice.covolume_ne_zero (embeddedSaturatedBoundaries d j))).mp
    (actualBoundary_covolume_ratio d j hj)

/-- The logarithmic torsion term has the sign required by χ(H⁰) − χ(H¹). -/
theorem actualBoundary_log_covolume (hj : Function.Injective j) :
    -Real.log (ZLattice.covolume (embeddedBoundaries d j)) +
      Real.log (ZLattice.covolume (embeddedSaturatedBoundaries d j)) =
        -Real.log (Nat.card (integralH1Torsion d) : ℝ) := by
  rw [← actualBoundary_covolume_ratio d j hj,
    Real.log_div (ZLattice.covolume_ne_zero (embeddedBoundaries d j) MeasureTheory.volume)
      (ZLattice.covolume_ne_zero (embeddedSaturatedBoundaries d j) MeasureTheory.volume)]
  ring

end ArithCoh.Faltings.ActualRR
