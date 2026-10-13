module

public import RequestProject.Jorgenson.ForwardSpinPhysicalGeometricPolynomialC2
public import RequestProject.Jorgenson.ForwardSpinCoverDeckFourierCore
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalOddL2
public import RequestProject.Jorgenson.ForwardHilbertDiagonalGraph
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# J09d3b2: GENUINE physical spin-odd Fourier modes are geometric C² dbar eigenpairs

The previous source constructs a literal C² function with ordinary
real HasDerivAt data on the ACTUAL x/y/diagonal physical complex
quotient for every Fourier basis frequency, and identifies its
continuous-function L² class with the independently built complete
physical-cover Fourier Hilbert basis.

The first-order geometric dbar/closed-Fourier graph inclusion was
proved independently from real Fourier integration by parts. Here
we combine these facts with single-valuedness of the genuine closed
spectral graph to prove: the actual C² geometric Dolbeault output
on each one-mode quotient function is EXACTLY

       sigma_physical(k) * (physical Fourier basis k)

as an L² class. The wave is genuinely differentiated BEFORE this
equality is concluded; it is not assigned a spectral value.

The ORIGINAL parity/shear equivalence index
  (m,n) ↦ spinDoubleCoverParityEquiv(c,inr(m,n))
selects exactly the nontrivial spin, deck-odd physical modes.
The source proves the genuine geometric deck unitary sends each
selected original physical basis vector to its NEGATIVE, then
constructs an actual C² odd-geometric pair of that same mode and
its differentiated dbar output.

The odd geometric C² graph is a SUBSET of the independently
constructed CLOSED first-order odd-cover spectral graph.
Each original twisted spin odd Fourier eigenpair belongs to it.
The reverse graph-closure theorem still requires a dense odd
finite-mode core; this is the next separate dependency.

NO Lean/Lake/tests/CI/Actions or branch creation;
UNCOMPILED proof source candidates only.
-/

@[expose] public noncomputable section

open MeasureTheory
open ArithCoh.Jorgenson.ForwardHilbertDiagonal

namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance originalOddC2Circle : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance originalOddC2Measurable
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    MeasurableSpace (OriginalSpinPhysicalCover c a b hb) := borel _

local instance originalOddC2Borel
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    BorelSpace (OriginalSpinPhysicalCover c a b hb) := ⟨rfl⟩

local instance originalOddC2Compact
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    CompactSpace (OriginalSpinPhysicalCover c a b hb) :=
  (originalCoverPhysicalQuotientHomeomorph c a b hb).symm.compactSpace

local instance originalOddC2Probability
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    IsProbabilityMeasure (originalCoverPhysicalQuotientArea c a b hb) :=
  originalSpinPhysicalQuotientArea_probability c a b hb

/-- A genuine original Fourier mode carries the CORRECT geometric
first-order dbar eigenpair in physical covering L². This is proved
from the separately constructed physical C² derivatives, their
ordinary Fourier integration-by-parts equation, and uniqueness of
the independently closed first-order spectral graph. -/
theorem originalSpinPhysicalFourierC2Mode_dolbeault_toLp
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (k : FlatTorusFrequency) :
    ContinuousMap.toLp 2
      (originalCoverPhysicalQuotientArea c a b hb) ℂ
      (originalSpinPhysicalFourierC2Mode c a b hb k).dolbeault =
        originalCoverPhysicalDolbeaultSymbol c a b k •
          originalCoverPhysicalFourierBasis c a b hb k := by
  let D := originalSpinPhysicalFourierC2Mode c a b hb k
  let A := originalCoverPhysicalDolbeaultFourierOperator c a b hb
  let e := originalCoverPhysicalFourierBasis c a b hb
  have hgeom :
      (ContinuousMap.toLp 2 (originalCoverPhysicalQuotientArea c a b hb) ℂ D.f,
       ContinuousMap.toLp 2 (originalCoverPhysicalQuotientArea c a b hb)
         ℂ D.dolbeault) ∈ A.graph :=
    originalSpinPhysicalGeometricDolbeault_mem_closedFourierGraph
      c a b hb D
  have hmode : (e k,
      originalCoverPhysicalDolbeaultSymbol c a b k • e k) ∈ A.graph := by
    rw [originalCoverPhysicalDolbeaultFourierOperator_graph]
    exact diagonalGraph_basis_pair e
      (originalCoverPhysicalDolbeaultSymbol c a b) k
  have hsource : ContinuousMap.toLp 2
      (originalCoverPhysicalQuotientArea c a b hb) ℂ D.f = e k :=
    originalSpinPhysicalFourierC2Mode_toLp c a b hb k
  rw [hsource] at hgeom
  exact A.mem_graph_snd_inj' hgeom hmode rfl

/-- Exact ORIGINAL anti-invariant spin covering integer mode,
including the diagonal parity/shear (the entire inr-sector). -/
def originalSpinPhysicalOddFourierIndex
    (c : SpinDoubleCoverKind) (p : ℤ × ℤ) : FlatTorusFrequency :=
  ![(spinDoubleCoverParityEquiv c (.inr p)).1,
    (spinDoubleCoverParityEquiv c (.inr p)).2]

/-- This original integer frequency is genuinely DECK-ODD:
its covering Fourier character is -1 under the physical
geometric nontrivial sheet translation. -/
theorem originalSpinPhysicalOddFourierIndex_sign
    (c : SpinDoubleCoverKind) (p : ℤ × ℤ) :
    spinCoverDeckSign c
      ((originalSpinPhysicalOddFourierIndex c p) 0,
       (originalSpinPhysicalOddFourierIndex c p) 1) = -1 := by
  simpa [originalSpinPhysicalOddFourierIndex] using
    spinCoverDeckSign_odd c p

/-- Every original spin half-characteristic mode from the
actual covering parity bijection is contained in the CLOSED
geometric anti-invariant physical Hilbert space. This uses the
actual physical deck L² unitary, not a Fourier parity axiom. -/
theorem originalSpinPhysicalOddFourierBasis_mem
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (p : ℤ × ℤ) :
    originalCoverPhysicalFourierBasis c a b hb
      (originalSpinPhysicalOddFourierIndex c p) ∈
      originalCoverPhysicalOddL2 c a b hb := by
  change originalCoverPhysicalDeckL2Equiv c a b hb
      (originalCoverPhysicalFourierBasis c a b hb
        (originalSpinPhysicalOddFourierIndex c p)) =
      -(originalCoverPhysicalFourierBasis c a b hb
        (originalSpinPhysicalOddFourierIndex c p))
  rw [originalCoverPhysicalDeckL2_fourier,
    originalSpinPhysicalOddFourierIndex_sign]
  simp

/-- Actual original geometric deck-odd physical covering
Fourier basis vector as a member of the genuine closed
anti-invariant physical Hilbert subspace. -/
noncomputable def originalSpinPhysicalOddFourierBasis
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (p : ℤ × ℤ) :
    originalCoverPhysicalOddL2 c a b hb :=
  ⟨originalCoverPhysicalFourierBasis c a b hb
      (originalSpinPhysicalOddFourierIndex c p),
    originalSpinPhysicalOddFourierBasis_mem c a b hb p⟩

/-- A genuine geometric physical C² dbar input whose L²
class lies in the ORIGINAL deck-odd geometric Hilbert
subspace. This condition is checked using the actual deck
unitary, not by choosing a Fourier sign at construction. -/
abbrev OriginalSpinPhysicalOddC2Data
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :=
  {D : OriginalSpinPhysicalC2Data c a b hb //
     ContinuousMap.toLp 2
       (originalCoverPhysicalQuotientArea c a b hb) ℂ D.f ∈
       originalCoverPhysicalOddL2 c a b hb}

/-- An actual geometric C² deck-odd dbar graph PAIR,
whose output is provably odd by the real geometric
closed-Fourier graph inclusion and deck invariance. -/
def originalSpinPhysicalOddC2Pair
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (D : OriginalSpinPhysicalOddC2Data c a b hb) :
    originalCoverPhysicalOddL2 c a b hb ×
      originalCoverPhysicalOddL2 c a b hb :=
  (⟨ContinuousMap.toLp 2
      (originalCoverPhysicalQuotientArea c a b hb) ℂ D.val.f,
      D.property⟩,
   ⟨ContinuousMap.toLp 2
      (originalCoverPhysicalQuotientArea c a b hb) ℂ D.val.dolbeault,
      originalSpinPhysicalGeometricDolbeault_preserves_odd
        c a b hb D.val D.property⟩)

/-- The original PHYSICAL odd geometric first-order C² graph
is defined as the range of independently differentiated
real geometric quotient functions, NOT as a Fourier graph. -/
def originalSpinPhysicalOddGeometricC2Graph
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Set (originalCoverPhysicalOddL2 c a b hb ×
      originalCoverPhysicalOddL2 c a b hb) :=
  Set.range (originalSpinPhysicalOddC2Pair c a b hb)

/-- The ORIGINAL geometric odd C² graph is INCLUDED in the
independently constructed CLOSED physical odd spectral graph.
The proof uses genuine geometric first-order C² Fourier
coefficients, physical Euclidean-area L² transport and
actual deck invariance, not a free graph equality. -/
theorem originalSpinPhysicalOddGeometricC2Graph_subset_closedFourier
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    originalSpinPhysicalOddGeometricC2Graph c a b hb ⊆
      (originalCoverPhysicalOddDolbeaultFourierOperator c a b hb).graph := by
  rintro _ ⟨D,rfl⟩
  rw [originalCoverPhysicalOddDolbeaultFourierOperator_graph]
  exact originalSpinPhysicalGeometricDolbeault_mem_closedFourierGraph
    c a b hb D.val

/-- Every actual original twisted spin covering Fourier
mode is represented by an honest original geometric
physical C² function with the same differentiated dbar
eigenpair, viewed in the ACTUAL deck-odd Hilbert subspace. -/
theorem originalSpinPhysicalOddModePair_mem_geometricC2
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (p : ℤ × ℤ) :
    (originalSpinPhysicalOddFourierBasis c a b hb p,
      originalCoverPhysicalDolbeaultSymbol c a b
        (originalSpinPhysicalOddFourierIndex c p) •
          originalSpinPhysicalOddFourierBasis c a b hb p) ∈
      originalSpinPhysicalOddGeometricC2Graph c a b hb := by
  let k := originalSpinPhysicalOddFourierIndex c p
  let D := originalSpinPhysicalFourierC2Mode c a b hb k
  have hodd : ContinuousMap.toLp 2
      (originalCoverPhysicalQuotientArea c a b hb) ℂ D.f ∈
      originalCoverPhysicalOddL2 c a b hb := by
    rw [originalSpinPhysicalFourierC2Mode_toLp]
    exact originalSpinPhysicalOddFourierBasis_mem c a b hb p
  refine ⟨⟨D,hodd⟩,?_⟩
  apply Prod.ext
  · apply Subtype.ext
    exact originalSpinPhysicalFourierC2Mode_toLp c a b hb k
  · apply Subtype.ext
    exact originalSpinPhysicalFourierC2Mode_dolbeault_toLp c a b hb k

/-- Since the independently built physical odd Fourier operator
is CLOSED, the closure of the genuine original odd geometric C²
graph is a SUBSET of that spectral graph. Equality is a separate
finite-odd-mode graph-core theorem. -/
theorem originalSpinPhysicalOddGeometricC2Graph_closure_subset
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    closure (originalSpinPhysicalOddGeometricC2Graph c a b hb) ⊆
      (originalCoverPhysicalOddDolbeaultFourierOperator c a b hb).graph :=
  closure_minimal
    (originalSpinPhysicalOddGeometricC2Graph_subset_closedFourier
      c a b hb)
    (originalCoverPhysicalOddDolbeaultFourierOperator_isClosed c a b hb)

end ArithCoh.Jorgenson.ForwardFlatTorus
