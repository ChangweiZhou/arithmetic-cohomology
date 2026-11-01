module

public import RequestProject.Faltings.ActualArithmeticChiTorsion
public import Mathlib.GroupTheory.Index

/-!
# The exact embedded boundary index for arithmetic χ

The two lattices below are literal images of the original differential's
boundaries and saturated boundaries. No lattice or cardinality equality is
supplied. The realization map may in particular be the original module's
archimedean embedding restricted to the real span of its boundaries.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.Faltings.ActualRR

variable {R P0 P1 : Type*} [CommRing R]
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  (d : P0 →ₗ[R] P1)

/-- The actual boundary inclusion, now viewed over ℤ. -/
abbrev integralBoundarySublattice : Submodule ℤ (saturatedBoundaries d) :=
  (boundariesInsideSaturation d).restrictScalars ℤ

/-- Restriction of scalars does not replace or discard H¹ torsion. -/
def integralBoundaryQuotientEquivTorsion :
    (saturatedBoundaries d ⧸ integralBoundarySublattice d) ≃ₗ[ℤ]
      integralH1Torsion d :=
  (Submodule.Quotient.restrictScalarsEquiv ℤ (boundariesInsideSaturation d)).trans
    ((saturatedBoundaryQuotientEquivTorsion d).restrictScalars ℤ)

theorem integralBoundary_index :
    (integralBoundarySublattice d).toAddSubgroup.index = Nat.card (integralH1Torsion d) := by
  change Nat.card (saturatedBoundaries d ⧸ integralBoundarySublattice d) = _
  exact Nat.card_congr (integralBoundaryQuotientEquivTorsion d).toEquiv

variable {E : Type*} [AddCommGroup E] [Module ℤ E]
  (j : saturatedBoundaries d →ₗ[ℤ] E)

/-- Literal image of saturated boundaries in the chosen real realization. -/
def embeddedSaturatedBoundaries : Submodule ℤ E := LinearMap.range j

/-- Literal image of the original, unsaturated boundaries. -/
def embeddedBoundaries : Submodule ℤ E := (integralBoundarySublattice d).map j

theorem embeddedBoundaries_le : embeddedBoundaries d j ≤ embeddedSaturatedBoundaries d j := by
  rintro x ⟨y, hy, rfl⟩
  exact ⟨y, rfl⟩

/-- The index of the two actual embedded lattices is exactly H¹ torsion.
Injectivity is the ordinary faithfulness of the real realization, not a
determinant-index or norm identity assumption. -/
theorem embeddedBoundary_relIndex (hj : Function.Injective j) :
    (embeddedBoundaries d j).toAddSubgroup.relIndex
      (embeddedSaturatedBoundaries d j).toAddSubgroup = Nat.card (integralH1Torsion d) := by
  have ht : ((⊤ : Submodule ℤ (saturatedBoundaries d)).map j).toAddSubgroup =
      (embeddedSaturatedBoundaries d j).toAddSubgroup := by
    rw [Submodule.map_top]
    rfl
  change ((integralBoundarySublattice d).map j).toAddSubgroup.relIndex _ = _
  rw [← ht, Submodule.map_toAddSubgroup, Submodule.map_toAddSubgroup]
  rw [AddSubgroup.relIndex_map_map_of_injective _ _ hj]
  change (integralBoundarySublattice d).toAddSubgroup.relIndex ⊤ = _
  rw [AddSubgroup.relIndex_top_right, integralBoundary_index]

end ArithCoh.Faltings.ActualRR
