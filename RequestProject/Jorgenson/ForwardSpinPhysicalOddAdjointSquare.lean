module

public import RequestProject.Jorgenson.ForwardSpinPhysicalOddScalarDiagonal
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalOddDolbeaultFourierCore
public import RequestProject.Jorgenson.ForwardHilbertDiagonalAdjointSquare

/-! Full maximal adjoint-product comparison for the
existing original physical odd coefficient operator. No intrinsic form metric is supplied. -/

@[expose] public noncomputable section

open ArithCoh.Jorgenson.ForwardHilbertDiagonal

namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance originalOddAdjointClosedSubspace
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    IsClosed (originalCoverPhysicalOddL2 c a b hb :
      Set (OriginalCoverPhysicalL2 c a b hb)) :=
  originalCoverPhysicalOddL2_isClosed c a b hb

theorem originalCoverPhysicalOddDolbeaultFourierGraph_mem_iff
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f g : originalCoverPhysicalOddL2 c a b hb) :
    (f,g) ∈ originalCoverPhysicalOddDolbeaultFourierGraph c a b hb ↔
      ∀ p : ℤ × ℤ,
        inner ℂ (originalSpinPhysicalOddHilbertBasis c a b hb p) g =
          originalCoverPhysicalDolbeaultSymbol c a b
            (originalSpinPhysicalOddFourierIndex c p) *
              inner ℂ (originalSpinPhysicalOddHilbertBasis c a b hb p) f := by
  change ((f.val,g.val) ∈ (originalCoverPhysicalDolbeaultFourierOperator c a b hb).graph) ↔ _
  rw [originalCoverPhysicalDolbeaultFourierOperator_graph]
  exact originalCoverPhysicalOdd_diagonalGraph_mem_iff c a b hb
    (originalCoverPhysicalDolbeaultSymbol c a b) f g

theorem originalCoverPhysicalOddDolbeaultFourierOperator_eq_diagonal
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    originalCoverPhysicalOddDolbeaultFourierOperator c a b hb =
      diagonalOperator (originalSpinPhysicalOddHilbertBasis c a b hb)
        (fun p : ℤ × ℤ => originalCoverPhysicalDolbeaultSymbol c a b
          (originalSpinPhysicalOddFourierIndex c p)) := by
  apply LinearPMap.eq_of_eq_graph
  rw [originalCoverPhysicalOddDolbeaultFourierOperator_graph, diagonalOperator_graph]
  apply Submodule.ext
  intro p
  exact originalCoverPhysicalOddDolbeaultFourierGraph_mem_iff c a b hb p.1 p.2

theorem originalCoverPhysicalOddDolbeaultFourierOperator_dense_domain
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Dense ((originalCoverPhysicalOddDolbeaultFourierOperator c a b hb).domain :
      Set (originalCoverPhysicalOddL2 c a b hb)) := by
  rw [originalCoverPhysicalOddDolbeaultFourierOperator_eq_diagonal]
  exact diagonalOperator_dense_domain _ _

theorem originalCoverPhysicalOddDolbeaultFourierOperator_adjoint
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    (originalCoverPhysicalOddDolbeaultFourierOperator c a b hb).adjoint =
      diagonalOperator (originalSpinPhysicalOddHilbertBasis c a b hb)
        (fun p : ℤ × ℤ => star (originalCoverPhysicalDolbeaultSymbol c a b
          (originalSpinPhysicalOddFourierIndex c p))) := by
  letI : IsClosed (originalCoverPhysicalOddL2 c a b hb :
      Set (OriginalCoverPhysicalL2 c a b hb)) :=
    originalCoverPhysicalOddL2_isClosed c a b hb
  rw [originalCoverPhysicalOddDolbeaultFourierOperator_eq_diagonal]
  exact diagonalOperator_adjoint_complex _ _

/-- The output scale four is explicit. The quantified intermediate vector
and both maximal graph memberships retain the full composition-domain condition. -/
theorem originalCoverPhysicalOddDolbeault_adjointSquare_iff_scalar
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f z : originalCoverPhysicalOddL2 c a b hb) :
    (∃ y : originalCoverPhysicalOddL2 c a b hb,
      (f,y) ∈ (originalCoverPhysicalOddDolbeaultFourierOperator c a b hb).graph ∧
      (y,z) ∈ (originalCoverPhysicalOddDolbeaultFourierOperator c a b hb).adjoint.graph) ↔
    (f,(4 : ℂ) • z) ∈ (originalCoverPhysicalOddClosedLaplacian c a b hb).graph := by
  letI : IsClosed (originalCoverPhysicalOddL2 c a b hb :
      Set (OriginalCoverPhysicalL2 c a b hb)) :=
    originalCoverPhysicalOddL2_isClosed c a b hb
  let e := originalSpinPhysicalOddHilbertBasis c a b hb
  let μ := fun p : ℤ × ℤ => originalCoverPhysicalDolbeaultSymbol c a b
    (originalSpinPhysicalOddFourierIndex c p)
  have hscale (p : ℤ × ℤ) :
      (spinHalfEigenvalue a b (spinCoverEpsilon c) (spinCoverDelta c) p.1 p.2 : ℂ) =
        4 * (star (μ p) * μ p) := by
    have h := originalCoverPhysicalDolbeaultSymbol_normSq c a b hb
      (originalSpinPhysicalOddFourierIndex c p)
    rw [originalSpinPhysicalOddFourierIndex_eigenvalue] at h
    have hc := congrArg (fun x : ℝ => (x : ℂ)) h.symm
    push_cast at hc
    simpa only [μ, Complex.normSq_eq_conj_mul_self, starRingEnd_apply] using hc
  have hcomp :
      (∃ y : originalCoverPhysicalOddL2 c a b hb,
        (f,y) ∈ (originalCoverPhysicalOddDolbeaultFourierOperator c a b hb).graph ∧
        (y,z) ∈ (originalCoverPhysicalOddDolbeaultFourierOperator c a b hb).adjoint.graph) ↔
      (f,z) ∈ diagonalGraph e (fun p => star (μ p) * μ p) := by
    rw [originalCoverPhysicalOddDolbeaultFourierOperator_eq_diagonal,
      diagonalOperator_adjoint_complex]
    simpa only [e, μ, diagonalOperator_graph] using
      (diagonalGraph_star_mul_iff e μ f z).symm
  rw [hcomp, originalCoverPhysicalOddClosedLaplacian_eq_diagonal,
    diagonalOperator_graph]
  constructor
  · intro h p
    change inner ℂ (e p) ((4 : ℂ) • z) =
      (spinHalfEigenvalue a b (spinCoverEpsilon c) (spinCoverDelta c) p.1 p.2 : ℂ) *
        inner ℂ (e p) f
    rw [inner_smul_right, h p, hscale p]
    ring
  · intro h p
    change inner ℂ (e p) z = (star (μ p) * μ p) * inner ℂ (e p) f
    apply mul_left_cancel₀ (show (4 : ℂ) ≠ 0 by norm_num)
    have hp := h p
    change inner ℂ (e p) ((4 : ℂ) • z) =
      (spinHalfEigenvalue a b (spinCoverEpsilon c) (spinCoverDelta c) p.1 p.2 : ℂ) *
        inner ℂ (e p) f at hp
    rw [inner_smul_right, hscale p] at hp
    simpa only [mul_assoc] using hp

end ArithCoh.Jorgenson.ForwardFlatTorus
