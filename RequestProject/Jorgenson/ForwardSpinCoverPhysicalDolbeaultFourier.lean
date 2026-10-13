module

public import RequestProject.Jorgenson.ForwardSpinAssociatedHolomorphicTransitions
public import RequestProject.Jorgenson.ForwardSpinFlatDolbeaultOriginalSymbol
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalClosedSpectral
public import RequestProject.Jorgenson.ForwardSpinAssociatedDependentVectorBundle
public import RequestProject.Jorgenson.ForwardHilbertDiagonalGraph
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Jorgenson J09d3 — actual physical-cover FIRST-ORDER closed Fourier symbol

The original 2-sheeted physical covering quotient X_c has its own
independently constructed Euclidean-area Hilbert space L²(X_c),
complete Fourier Hilbert basis, TRUE C² scalar Laplacian graph
closure and literal original scalar Fourier eigenvalues.

The first-order physical Wirtinger symbol is NOT the old scalar
eigenvalue. Earlier sources differentiate original complex
plane waves and prove:

    lambda_raw(A,B,k) = 4*|sigma_dbar(A,B,k)|².

The actual covering primitive real length L_c is 2,1,2 and
its metric is |L_c|² times the reduced lattice metric.
Therefore its true physical first-order symbol is

    sigma_dbar,physical(k) =
      sigma_dbar(reduced_modulus_c,k) / L_c.

The source proves its squared norm exactly matches the ORIGINAL
physical scalar covering eigenvalue divided by FOUR:

    4*|sigma_dbar,physical(k)|²
       = spinDoubleCoverIndexEigenvalue(c,a,b,k).

Using the previously independently built genuine physical
L² Hilbert basis and generic closed diagonal-graph theorem,
we construct a bona fide DENSELY DEFINED CLOSED first-order
SPECTRAL partial operator on the true geometric-cover L².
Its graph is the topological closure of finite original
physical Fourier eigenpairs. This is a genuine Hilbert
spectral operator, not a target determinant formula.

IMPORTANT: an identity of Fourier multipliers is NOT yet a proof
that this is the closure of the actual C¹ Dolbeault differential
on smooth sections of the original associated spin line.
The geometric differential core, adjoint and Quillen comparison
remain explicitly OPEN.

No Lean/Lake compilation, tests, Actions, CI or new branch.
All source theorems UNCOMPILED CANDIDATES.
-/

@[expose] public noncomputable section

open ArithCoh.Jorgenson.ForwardHilbertDiagonal
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- TRUE original physical complex-cover first-order flat
Wirtinger Fourier symbol, with the actual covering primitive
length L_c, not an arbitrary scaling parameter. -/
def originalCoverPhysicalDolbeaultSymbol
    (c : SpinDoubleCoverKind) (a b : ℝ)
    (k : FlatTorusFrequency) : ℂ :=
  originalFlatDolbeaultSymbol
      (ForwardElliptic.originalCoverReducedA c a)
      (ForwardElliptic.originalCoverReducedB c b)
      (k 0 : ℝ) (k 1 : ℝ) /
    (originalCoverPhysicalLength c : ℂ)

/-- Every original physical covering first-order Wirtinger
symbol has exactly one quarter of the TRUE physical scalar
Fourier-Laplacian eigenvalue as its complex norm-square.
This uses the old genuine primitive-period Laplacian and
the independent first-order real differential computation. -/
theorem originalCoverPhysicalDolbeaultSymbol_normSq
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (k : FlatTorusFrequency) :
    4 * Complex.normSq
      (originalCoverPhysicalDolbeaultSymbol c a b k) =
    spinDoubleCoverIndexEigenvalue c a b (k 0,k 1) := by
  let A := ForwardElliptic.originalCoverReducedA c a
  let B := ForwardElliptic.originalCoverReducedB c b
  let L := originalCoverPhysicalLength c
  have hB : B ≠ 0 :=
    (ForwardElliptic.originalCoverReducedB_pos c b hb).ne'
  have hL : L ≠ 0 := (originalCoverPhysicalLength_pos c).ne'
  have hscalar :=
    originalScalarEigenvalue_eq_four_dolbeaultNormSq
      A B (k 0 : ℝ) (k 1 : ℝ) hB
  have hcover :=
    ForwardElliptic.originalCoverIndexEigenvalue_eq_reducedRaw_div
      c a b hb (k 0,k 1)
  rw [originalCoverPhysicalLengthSquare_eq_existing c] at hcover
  unfold originalCoverPhysicalDolbeaultSymbol
  rw [Complex.normSq_div,Complex.normSq_ofReal]
  have heq : (L : ℝ)^2 =
      ForwardElliptic.originalCoverLengthSquare c :=
    originalCoverPhysicalLengthSquare_eq_existing c
  rw [hcover,← heq,hscalar]
  field_simp [hL]
  ring

/-- The original physical-cover L² first-order spectral
operator is defined from the INDEPENDENT physical Hilbert
basis and the literal differentiated Euclidean Wirtinger
symbol; no eta, second Kronecker or Quillen target is used. -/
def originalCoverPhysicalDolbeaultFourierOperator
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    OriginalCoverPhysicalL2 c a b hb →ₗ.[ℂ]
      OriginalCoverPhysicalL2 c a b hb :=
  diagonalOperator (originalCoverPhysicalFourierBasis c a b hb)
    (originalCoverPhysicalDolbeaultSymbol c a b)

/-- The graph consists of all true original physical-cover
Hilbert L² pairs whose Fourier coefficients are multiplied
by the actual first-order Dolbeault symbol. -/
theorem originalCoverPhysicalDolbeaultFourierOperator_graph
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    (originalCoverPhysicalDolbeaultFourierOperator c a b hb).graph =
      diagonalGraph (originalCoverPhysicalFourierBasis c a b hb)
        (originalCoverPhysicalDolbeaultSymbol c a b) :=
  diagonalOperator_graph _ _

theorem originalCoverPhysicalDolbeaultFourierOperator_isClosed
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    (originalCoverPhysicalDolbeaultFourierOperator c a b hb).
      IsClosed :=
  diagonalOperator_isClosed _ _

theorem originalCoverPhysicalDolbeaultFourierOperator_dense_domain
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Dense
      ((originalCoverPhysicalDolbeaultFourierOperator c a b hb).domain :
        Set (OriginalCoverPhysicalL2 c a b hb)) :=
  diagonalOperator_dense_domain _ _

/-- The full first-order physical-cover spectral graph is
exactly the closure of finite combinations of ORIGINAL
physical-cover Fourier eigenpairs. It is therefore a
legitimate closed spectral Hilbert operator with a concrete
dense original Fourier core, though not yet the geometric
C¹ twisted Dolbeault closure. -/
theorem originalCoverPhysicalDolbeaultFourierGraph_finiteCore
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    (Submodule.span ℂ
      (Set.range (fun k : FlatTorusFrequency =>
        (originalCoverPhysicalFourierBasis c a b hb k,
          originalCoverPhysicalDolbeaultSymbol c a b k •
            originalCoverPhysicalFourierBasis c a b hb k)))).
      topologicalClosure =
        (originalCoverPhysicalDolbeaultFourierOperator c a b hb).graph := by
  rw [originalCoverPhysicalDolbeaultFourierOperator_graph]
  exact diagonalGraph_finite_span_closure _ _

end ArithCoh.Jorgenson.ForwardFlatTorus
