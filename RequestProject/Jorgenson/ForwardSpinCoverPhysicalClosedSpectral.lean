module

public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalClosedGraph
public import RequestProject.Jorgenson.ForwardSpinCoverReducedPeriodSpectrum
public import RequestProject.Jorgenson.ForwardHilbertDiagonalSelfAdjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# ORIGINAL PHYSICAL two-sheeted covering C² closure = CLOSED scalar Laplacian

The actual physical quotient lattice, normalized Euclidean cell
measure and geometric L² unitary were constructed independently.
The previous source transported the original-complex reduced-quotient
C² differential graph through the geometric period-coordinate
L² equivalence and the TRUE inverse metric scale 1/L².

This file identifies its closure with the spectral graph of the
genuine x/y/diagonal covering Fourier eigenvalues, and constructs
the actual CLOSED PHYSICAL scalar Laplacian from that C² graph
closure (not from an eta-valued target or a free diagonal record).

Crucially the basis is the Hilbert basis of the ORIGINAL physical
quotient L², obtained from the proved Euclidean area unitary. Its
coordinate comparison to the separately proved reduced quotient
basis is an equality of two true geometric L² images.

The result is an unbounded densely defined, closed self-adjoint
scalar Laplacian on each of the three ORIGINAL PHYSICAL 2:1 covers.
The canonical spin-section and twisted Dolbeault/Dirac operator
remain separate J09d/J09e tasks.

The independently constructed original physical carriers and scalar differential graph are retained.
-/

@[expose] public noncomputable section

open MeasureTheory
open ArithCoh.Jorgenson.ForwardHilbertDiagonal

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- The new physical-cover Fourier basis is the image of the
actual old REDUCED geometric Fourier basis under the unitary
between the two independently constructed quotient L² spaces. -/
theorem originalCoverPhysicalFourierBasis_eq_reduced_image
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (k : FlatTorusFrequency) :
    originalCoverPhysicalFourierBasis c a b hb k =
      originalCoverReducedToPhysicalL2Equiv c a b hb
        (flatComplexFourierBasis
          (ForwardElliptic.originalCoverReducedA c a)
          (ForwardElliptic.originalCoverReducedB c b)
          (ForwardElliptic.originalCoverReducedB_pos c b hb).ne' k) := by
  rw [originalCoverPhysicalFourierBasis_apply,
    flatComplexFourierBasis_apply]
  let U := flatComplexQuotientL2Equiv
    (ForwardElliptic.originalCoverReducedA c a)
    (ForwardElliptic.originalCoverReducedB c b)
    (ForwardElliptic.originalCoverReducedB_pos c b hb).ne'
  change
    originalCoverPhysicalL2Equiv c a b hb
      (UnitAddTorus.mFourierLp 2 k) =
    (U.symm.trans (originalCoverPhysicalL2Equiv c a b hb))
      (U (UnitAddTorus.mFourierLp 2 k))
  rw [LinearIsometryEquiv.trans_apply,U.symm_apply_apply]

/-- Physical Fourier coefficients and reduced original-complex
coefficients are identified by the actual geometric L²
homothety/coordinate-unitary map, not by a record field. -/
theorem originalCoverPhysicalFourierBasis_inner_reduced
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (k : FlatTorusFrequency) (f : OriginalCoverPhysicalL2 c a b hb) :
    inner ℂ (originalCoverPhysicalFourierBasis c a b hb k) f =
      inner ℂ
        (flatComplexFourierBasis
          (ForwardElliptic.originalCoverReducedA c a)
          (ForwardElliptic.originalCoverReducedB c b)
          (ForwardElliptic.originalCoverReducedB_pos c b hb).ne' k)
        ((originalCoverReducedToPhysicalL2Equiv c a b hb).symm f) := by
  rw [originalCoverPhysicalFourierBasis_eq_reduced_image]
  let U := originalCoverReducedToPhysicalL2Equiv c a b hb
  calc
    inner ℂ (U (flatComplexFourierBasis _ _ _ k)) f =
      inner ℂ (U (flatComplexFourierBasis _ _ _ k))
        (U (U.symm f)) := by rw [U.apply_symm_apply]
    _ = inner ℂ (flatComplexFourierBasis _ _ _ k)
          (U.symm f) := U.inner_map_map _ _

/-- The physical covering L² Laplace graph closure is EXACTLY
the Fourier coefficient graph for the ORIGINAL covering eigenvalues
coming from the C² differentiated physical plane. -/
theorem originalCoverPhysicalClosedGraph_mem_iff
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f g : OriginalCoverPhysicalL2 c a b hb) :
    (f,g) ∈ originalCoverPhysicalClosedGraph c a b hb ↔
      ∀ k : FlatTorusFrequency,
        inner ℂ (originalCoverPhysicalFourierBasis c a b hb k) g =
          (spinDoubleCoverIndexEigenvalue c a b (k 0,k 1) : ℂ) *
            inner ℂ (originalCoverPhysicalFourierBasis c a b hb k) f := by
  let A := ForwardElliptic.originalCoverReducedA c a
  let B := ForwardElliptic.originalCoverReducedB c b
  let hB := (ForwardElliptic.originalCoverReducedB_pos c b hb).ne'
  let U := originalCoverReducedToPhysicalL2Equiv c a b hb
  let K : ℂ := (originalCoverPhysicalLength c : ℂ)^2
  have hK : K ≠ 0 := originalCoverPhysicalLengthSquare_ne_zero c
  have hscale (k : FlatTorusFrequency) :
      (flatTorusEigenvalue A B (k 0) (k 1) : ℂ) =
        K * (spinDoubleCoverIndexEigenvalue c a b (k 0,k 1) : ℂ) := by
    have heq := ForwardElliptic.originalCoverIndexEigenvalue_eq_reducedRaw_div
      c a b hb (k 0,k 1)
    have hlen : (ForwardElliptic.originalCoverLengthSquare c : ℂ) = K := by
      dsimp only [K]
      exact_mod_cast (originalCoverPhysicalLengthSquare_eq_existing c).symm
    have heqC := congrArg (fun x : ℝ => (x : ℂ)) heq
    push_cast at heqC
    rw [hlen] at heqC
    change (spinDoubleCoverIndexEigenvalue c a b (k 0,k 1) : ℂ) =
      (flatTorusEigenvalue A B (k 0) (k 1) : ℂ) / K at heqC
    rw [heqC]
    field_simp [hK] <;> ring
  have hgeom :
      (f,g) ∈ originalCoverPhysicalClosedGraph c a b hb ↔
        ∀ k : FlatTorusFrequency,
          K * inner ℂ (originalCoverPhysicalFourierBasis c a b hb k) g =
            (flatTorusEigenvalue A B (k 0) (k 1) : ℂ) *
              inner ℂ (originalCoverPhysicalFourierBasis c a b hb k) f := by
    unfold originalCoverPhysicalClosedGraph
    rw [originalCoverPhysicalC2Graph_closure,
      flatComplexClosedLaplacian_graph,
      Homeomorph.image_eq_preimage_symm]
    change (U.symm f,K • U.symm g) ∈
      closure (flatComplexC2Graph A B hB) ↔ _
    rw [flatComplexC2Graph_closure_mem]
    simpa only [A, B, hB, U, inner_smul_right, map_smul,
      originalCoverPhysicalFourierBasis_inner_reduced]
  rw [hgeom]
  constructor
  · intro h k
    have hk := h k
    rw [hscale k] at hk
    apply mul_left_cancel₀ hK
    simpa only [mul_assoc] using hk
  · intro h k
    rw [hscale k,h k]
    ring

/-- The original actual physical-cover C² graph closure is
the complete independently constructed Fourier DIAGONAL graph
of the original signed covering frequencies. -/
theorem originalCoverPhysicalC2Graph_closure_eq_diagonal
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    closure (originalCoverPhysicalC2Graph c a b hb) =
      (diagonalGraph (originalCoverPhysicalFourierBasis c a b hb)
        (fun k : FlatTorusFrequency =>
          (spinDoubleCoverIndexEigenvalue c a b (k 0,k 1) : ℂ)) :
        Set (OriginalCoverPhysicalL2 c a b hb ×
          OriginalCoverPhysicalL2 c a b hb)) := by
  ext p
  exact originalCoverPhysicalClosedGraph_mem_iff c a b hb p.1 p.2

/-- The C² differential graph has a linear-span closure equal to
the genuine covering diagonal graph, as in the old original-complex
scalar C² theorem, but now on the REAL physical 2-sheet cover. -/
theorem originalCoverPhysicalC2_span_closure
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    (Submodule.span ℂ (originalCoverPhysicalC2Graph c a b hb)).topologicalClosure =
      diagonalGraph (originalCoverPhysicalFourierBasis c a b hb)
        (fun k : FlatTorusFrequency =>
          (spinDoubleCoverIndexEigenvalue c a b (k 0,k 1) : ℂ)) := by
  have h := originalCoverPhysicalC2Graph_closure_eq_diagonal c a b hb
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      intro p hp
      exact h ▸ subset_closure hp
    · exact diagonalGraph_isClosed _ _
  · intro p hp
    have hc : p ∈ closure (originalCoverPhysicalC2Graph c a b hb) :=
      h.symm ▸ hp
    exact Submodule.closure_subset_topologicalClosure_span
      (R := ℂ) _ hc

/-- The PHYSICAL scalar covering Laplacian is constructed FROM
the closed original-C² differential graph via its graph submodule.
It is not a newly defined formal diagonal operator. -/
def originalCoverPhysicalClosedLaplacian
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    OriginalCoverPhysicalL2 c a b hb →ₗ.[ℂ]
      OriginalCoverPhysicalL2 c a b hb :=
  (Submodule.span ℂ (originalCoverPhysicalC2Graph c a b hb)).topologicalClosure.toLinearPMap

/-- The actual closed differential covering operator has the
independently derived ORIGINAL scalar cover Fourier eigenvalues. -/
theorem originalCoverPhysicalClosedLaplacian_eq_diagonal
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    originalCoverPhysicalClosedLaplacian c a b hb =
      diagonalOperator (originalCoverPhysicalFourierBasis c a b hb)
        (fun k : FlatTorusFrequency =>
          (spinDoubleCoverIndexEigenvalue c a b (k 0,k 1) : ℂ)) := by
  unfold originalCoverPhysicalClosedLaplacian
  rw [originalCoverPhysicalC2_span_closure]
  rfl

theorem originalCoverPhysicalClosedLaplacian_isClosed
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    (originalCoverPhysicalClosedLaplacian c a b hb).IsClosed := by
  rw [originalCoverPhysicalClosedLaplacian_eq_diagonal]
  exact diagonalOperator_isClosed _ _

theorem originalCoverPhysicalClosedLaplacian_dense_domain
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Dense ((originalCoverPhysicalClosedLaplacian c a b hb).domain :
      Set (OriginalCoverPhysicalL2 c a b hb)) := by
  rw [originalCoverPhysicalClosedLaplacian_eq_diagonal]
  exact diagonalOperator_dense_domain _ _

theorem originalCoverPhysicalClosedLaplacian_selfAdjoint
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    IsSelfAdjoint (originalCoverPhysicalClosedLaplacian c a b hb) := by
  rw [originalCoverPhysicalClosedLaplacian_eq_diagonal]
  exact diagonalOperator_selfAdjoint _ _

end ArithCoh.Jorgenson.ForwardFlatTorus
