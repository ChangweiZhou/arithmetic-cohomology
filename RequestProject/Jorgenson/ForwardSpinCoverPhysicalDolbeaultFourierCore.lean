module

public import RequestProject.Jorgenson.ForwardSpinFlatDolbeaultSymbolCore
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalClosedSpectral
public import RequestProject.Jorgenson.ForwardHilbertDiagonalGraph
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Physical scalar-coefficient
Wirtinger Fourier graph; intrinsic spin-line/form metric comparison remains separate. -/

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
  unfold originalCoverPhysicalDolbeaultSymbol
  rw [Complex.normSq_div,Complex.normSq_ofReal]
  change 4 * (Complex.normSq (originalFlatDolbeaultSymbol A B (k 0 : ℝ) (k 1 : ℝ)) / (L * L)) = _
  have heq : (L : ℝ)^2 =
      ForwardElliptic.originalCoverLengthSquare c :=
    originalCoverPhysicalLengthSquare_eq_existing c
  rw [hcover,← heq,hscalar]
  field_simp [hL] <;> ring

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
    (originalCoverPhysicalDolbeaultFourierOperator c a b hb).IsClosed :=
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
            originalCoverPhysicalFourierBasis c a b hb k)))).topologicalClosure =
        (originalCoverPhysicalDolbeaultFourierOperator c a b hb).graph := by
  rw [originalCoverPhysicalDolbeaultFourierOperator_graph]
  exact diagonalGraph_finite_span_closure _ _

end ArithCoh.Jorgenson.ForwardFlatTorus
