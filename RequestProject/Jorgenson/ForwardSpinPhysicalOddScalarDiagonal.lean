module

public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalOddClosed
public import RequestProject.Jorgenson.ForwardSpinPhysicalOddHilbertBasis
public import RequestProject.Jorgenson.ForwardHilbertDiagonalSelfAdjoint
public import Mathlib.Tactic.FinCases

/-! Identify the original restricted physical scalar graph
on the complete original odd basis. No replacement operator or intrinsic form metric is supplied. -/

@[expose] public noncomputable section

open ArithCoh.Jorgenson.ForwardHilbertDiagonal

namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance originalOddScalarClosedSubspace
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    IsClosed (originalCoverPhysicalOddL2 c a b hb :
      Set (OriginalCoverPhysicalL2 c a b hb)) :=
  originalCoverPhysicalOddL2_isClosed c a b hb

theorem originalSpinPhysicalOddFourierIndex_eigenvalue
    (c : SpinDoubleCoverKind) (a b : ℝ) (p : ℤ × ℤ) :
    spinDoubleCoverIndexEigenvalue c a b
      ((originalSpinPhysicalOddFourierIndex c p) 0,
       (originalSpinPhysicalOddFourierIndex c p) 1) =
      spinHalfEigenvalue a b (spinCoverEpsilon c) (spinCoverDelta c) p.1 p.2 := by
  simpa only [spinDoubleCoverIndexEigenvalue, originalSpinPhysicalOddFourierIndex,
    Matrix.cons_val_zero, Matrix.cons_val_one] using spinDoubleCoverOdd_mode c a b p

theorem originalSpinPhysicalOddHilbertBasis_inner
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (p : ℤ × ℤ) (f : originalCoverPhysicalOddL2 c a b hb) :
    inner ℂ (originalSpinPhysicalOddHilbertBasis c a b hb p) f =
      inner ℂ (originalCoverPhysicalFourierBasis c a b hb
        (originalSpinPhysicalOddFourierIndex c p)) f.val := by
  rw [originalSpinPhysicalOddHilbertBasis_apply]
  rfl

theorem originalCoverPhysicalOdd_even_coefficient_zero
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (k : FlatTorusFrequency) (hs : spinCoverDeckSign c (k 0,k 1) = 1)
    (f : originalCoverPhysicalOddL2 c a b hb) :
    inner ℂ (originalCoverPhysicalFourierBasis c a b hb k) f.val = 0 := by
  have h := originalCoverPhysicalFourier_inner_deck c a b hb k f.val
  rw [f.property, inner_neg_right, hs, one_mul] at h
  exact CharZero.neg_eq_self_iff.mp h

theorem originalCoverPhysicalOdd_diagonalGraph_mem_iff
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (μ : FlatTorusFrequency → ℂ)
    (f g : originalCoverPhysicalOddL2 c a b hb) :
    (f.val,g.val) ∈ diagonalGraph (originalCoverPhysicalFourierBasis c a b hb) μ ↔
      ∀ p : ℤ × ℤ,
        inner ℂ (originalSpinPhysicalOddHilbertBasis c a b hb p) g =
          μ (originalSpinPhysicalOddFourierIndex c p) *
            inner ℂ (originalSpinPhysicalOddHilbertBasis c a b hb p) f := by
  constructor
  · intro h p
    rw [originalSpinPhysicalOddHilbertBasis_inner,
      originalSpinPhysicalOddHilbertBasis_inner]
    exact h (originalSpinPhysicalOddFourierIndex c p)
  · intro h k
    obtain ⟨q,hq⟩ := (spinDoubleCoverParityEquiv c).surjective (k 0,k 1)
    cases q with
    | inl p =>
        have hs : spinCoverDeckSign c (k 0,k 1) = 1 := by
          rw [← hq]
          exact spinCoverDeckSign_even c p
        rw [originalCoverPhysicalOdd_even_coefficient_zero c a b hb k hs g,
          originalCoverPhysicalOdd_even_coefficient_zero c a b hb k hs f, mul_zero]
    | inr p =>
        have hk : originalSpinPhysicalOddFourierIndex c p = k := by
          funext i
          fin_cases i
          · simpa [originalSpinPhysicalOddFourierIndex] using congrArg Prod.fst hq
          · simpa [originalSpinPhysicalOddFourierIndex] using congrArg Prod.snd hq
        rw [← hk]
        simpa only [originalSpinPhysicalOddHilbertBasis_inner] using h p

theorem originalCoverPhysicalOddClosedGraph_mem_iff
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f g : originalCoverPhysicalOddL2 c a b hb) :
    (f,g) ∈ originalCoverPhysicalOddClosedGraphSubmodule c a b hb ↔
      ∀ p : ℤ × ℤ,
        inner ℂ (originalSpinPhysicalOddHilbertBasis c a b hb p) g =
          (spinHalfEigenvalue a b (spinCoverEpsilon c) (spinCoverDelta c) p.1 p.2 : ℂ) *
            inner ℂ (originalSpinPhysicalOddHilbertBasis c a b hb p) f := by
  change ((f.val,g.val) ∈ (originalCoverPhysicalClosedLaplacian c a b hb).graph) ↔ _
  rw [originalCoverPhysicalClosedLaplacian_eq_diagonal, diagonalOperator_graph]
  simpa only [originalSpinPhysicalOddFourierIndex_eigenvalue] using
    originalCoverPhysicalOdd_diagonalGraph_mem_iff c a b hb
      (fun k => (spinDoubleCoverIndexEigenvalue c a b (k 0,k 1) : ℂ)) f g

theorem originalCoverPhysicalOddClosedLaplacian_eq_diagonal
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    originalCoverPhysicalOddClosedLaplacian c a b hb =
      diagonalOperator (originalSpinPhysicalOddHilbertBasis c a b hb)
        (fun p : ℤ × ℤ =>
          (spinHalfEigenvalue a b (spinCoverEpsilon c) (spinCoverDelta c) p.1 p.2 : ℂ)) := by
  apply LinearPMap.eq_of_eq_graph
  rw [originalCoverPhysicalOddClosedLaplacian_graph, diagonalOperator_graph]
  apply Submodule.ext
  intro p
  exact originalCoverPhysicalOddClosedGraph_mem_iff c a b hb p.1 p.2

theorem originalCoverPhysicalOddClosedLaplacian_dense_domain
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Dense ((originalCoverPhysicalOddClosedLaplacian c a b hb).domain :
      Set (originalCoverPhysicalOddL2 c a b hb)) := by
  rw [originalCoverPhysicalOddClosedLaplacian_eq_diagonal]
  exact diagonalOperator_dense_domain _ _

theorem originalCoverPhysicalOddClosedLaplacian_selfAdjoint
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    IsSelfAdjoint (originalCoverPhysicalOddClosedLaplacian c a b hb) := by
  letI : IsClosed (originalCoverPhysicalOddL2 c a b hb :
      Set (OriginalCoverPhysicalL2 c a b hb)) :=
    originalCoverPhysicalOddL2_isClosed c a b hb
  rw [originalCoverPhysicalOddClosedLaplacian_eq_diagonal]
  exact diagonalOperator_selfAdjoint _ _

/-- The actual restricted scalar operator has no harmonic zero vector.
The uniform half-spin gap and completeness are both derived predecessors. -/
theorem originalCoverPhysicalOddClosedLaplacian_zero_mode
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : originalCoverPhysicalOddL2 c a b hb)
    (hf : (f,0) ∈ (originalCoverPhysicalOddClosedLaplacian c a b hb).graph) :
    f = 0 := by
  rw [originalCoverPhysicalOddClosedLaplacian_eq_diagonal,
    diagonalOperator_graph] at hf
  apply (originalSpinPhysicalOddHilbertBasis c a b hb).repr.injective
  apply lp.ext
  funext p
  have hnonzero :
      (spinHalfEigenvalue a b (spinCoverEpsilon c) (spinCoverDelta c) p.1 p.2 : ℂ) ≠ 0 := by
    exact_mod_cast spinHalfEigenvalue_nontrivial_ne_zero a b hb.ne'
      (spinCoverEpsilon c) (spinCoverDelta c) (spinCoverCharacter_nontrivial c) p.1 p.2
  have hprod :
      (spinHalfEigenvalue a b (spinCoverEpsilon c) (spinCoverDelta c) p.1 p.2 : ℂ) *
        inner ℂ (originalSpinPhysicalOddHilbertBasis c a b hb p) f = 0 := by
    simpa only [inner_zero_right] using (hf p).symm
  have hz := (mul_eq_zero.mp hprod).resolve_left hnonzero
  simpa only [HilbertBasis.repr_apply_apply, inner_zero_right] using hz

end ArithCoh.Jorgenson.ForwardFlatTorus
