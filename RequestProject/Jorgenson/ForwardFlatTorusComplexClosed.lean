module

public import RequestProject.Jorgenson.ForwardFlatTorusComplexSpectrum

/-! The original-complex closed Laplacian is constructed from the actual
C2 differential graph. Its diagonal representation and self-adjointness are theorems. -/

@[expose] public noncomputable section

open MeasureTheory
open ArithCoh.Jorgenson.ForwardHilbertDiagonal

namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance flatComplexClosedCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance flatComplexClosedQuotientMeasurable (a b : ℝ) (hb : b ≠ 0) :
    MeasurableSpace (ℂ ⧸ flatComplexPeriodLattice a b hb) := borel _
local instance flatComplexClosedQuotientBorel (a b : ℝ) (hb : b ≠ 0) :
    BorelSpace (ℂ ⧸ flatComplexPeriodLattice a b hb) := ⟨rfl⟩

theorem flatComplexC2Graph_closure_eq_diagonal (a b : ℝ) (hb : b ≠ 0) :
    closure (flatComplexC2Graph a b hb) =
      (diagonalGraph (flatComplexFourierBasis a b hb)
        (fun k => (flatTorusEigenvalue a b (k 0) (k 1) : ℂ)) :
          Set (FlatComplexQuotientL2 a b hb × FlatComplexQuotientL2 a b hb)) := by
  ext p
  exact flatComplexC2Graph_closure_mem a b hb p.1 p.2

/-- Taking a linear span does not enlarge the proved actual differential graph closure. -/
theorem flatComplexC2_span_closure (a b : ℝ) (hb : b ≠ 0) :
    (Submodule.span ℂ (flatComplexC2Graph a b hb)).topologicalClosure =
      diagonalGraph (flatComplexFourierBasis a b hb)
        (fun k => (flatTorusEigenvalue a b (k 0) (k 1) : ℂ)) := by
  have h := flatComplexC2Graph_closure_eq_diagonal a b hb
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      intro p hp
      exact h ▸ subset_closure hp
    · exact diagonalGraph_isClosed _ _
  · intro p hp
    have hc : p ∈ closure (flatComplexC2Graph a b hb) := h.symm ▸ hp
    exact Submodule.closure_subset_topologicalClosure_span (R := ℂ) _ hc

/-- Defined from the actual original-complex C2 differential graph, rather than a diagonal replacement. -/
def flatComplexClosedLaplacian (a b : ℝ) (hb : b ≠ 0) :
    FlatComplexQuotientL2 a b hb →ₗ.[ℂ] FlatComplexQuotientL2 a b hb :=
  (Submodule.span ℂ (flatComplexC2Graph a b hb)).topologicalClosure.toLinearPMap

theorem flatComplexClosedLaplacian_eq_diagonal (a b : ℝ) (hb : b ≠ 0) :
    flatComplexClosedLaplacian a b hb =
      diagonalOperator (flatComplexFourierBasis a b hb)
        (fun k => (flatTorusEigenvalue a b (k 0) (k 1) : ℂ)) := by
  unfold flatComplexClosedLaplacian
  rw [flatComplexC2_span_closure]
  rfl

theorem flatComplexClosedLaplacian_graph (a b : ℝ) (hb : b ≠ 0) :
    ((flatComplexClosedLaplacian a b hb).graph :
      Set (FlatComplexQuotientL2 a b hb × FlatComplexQuotientL2 a b hb)) =
        closure (flatComplexC2Graph a b hb) := by
  rw [flatComplexClosedLaplacian_eq_diagonal, diagonalOperator_graph,
    flatComplexC2Graph_closure_eq_diagonal]

theorem flatComplexClosedLaplacian_isClosed (a b : ℝ) (hb : b ≠ 0) :
    (flatComplexClosedLaplacian a b hb).IsClosed := by
  rw [flatComplexClosedLaplacian_eq_diagonal]
  exact diagonalOperator_isClosed _ _

theorem flatComplexClosedLaplacian_dense_domain (a b : ℝ) (hb : b ≠ 0) :
    Dense ((flatComplexClosedLaplacian a b hb).domain : Set (FlatComplexQuotientL2 a b hb)) := by
  rw [flatComplexClosedLaplacian_eq_diagonal]
  exact diagonalOperator_dense_domain _ _

theorem flatComplexClosedLaplacian_selfAdjoint (a b : ℝ) (hb : b ≠ 0) :
    IsSelfAdjoint (flatComplexClosedLaplacian a b hb) := by
  rw [flatComplexClosedLaplacian_eq_diagonal]
  exact diagonalOperator_selfAdjoint _ _

end ArithCoh.Jorgenson.ForwardFlatTorus
