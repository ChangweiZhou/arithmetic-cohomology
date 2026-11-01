module

public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalOddL2
public import Mathlib.Tactic.FinCases

/-!
# Original physical odd modes

Original declarations and
actual quotient/measure/unitary carriers are retained.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Jorgenson.ForwardFlatTorus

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


end ArithCoh.Jorgenson.ForwardFlatTorus
