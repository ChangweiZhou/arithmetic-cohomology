module

public import RequestProject.Jorgenson.ForwardOriginalSpinCoverParityCore

/-! Original concrete x/y/diagonal cover dispatch and character declarations.
Validation status belongs to a separate source-bound receipt. No spectral or geometric comparison is assumed. -/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardFlatTorus

inductive SpinDoubleCoverKind
  | x
  | y
  | diagonal
  deriving DecidableEq

/-- Three ORIGINAL covers, not an uninterpreted family of spectra. -/
def spinDoubleCoverEigenvalue (c : SpinDoubleCoverKind)
    (a b : ℝ) (r n : ℤ) : ℝ :=
  match c with
  | .x => xSpinCoverEigenvalue a b r n
  | .y => ySpinCoverEigenvalue a b r n
  | .diagonal => diagonalSpinCoverEigenvalue a b r n

def spinDoubleCoverParityEquiv (c : SpinDoubleCoverKind) :
    Sum (ℤ × ℤ) (ℤ × ℤ) ≃ ℤ × ℤ :=
  match c with
  | .x => xSpinCoverParityEquiv
  | .y => ySpinCoverParityEquiv
  | .diagonal => diagonalSpinCoverParityEquiv

def spinCoverEpsilon : SpinDoubleCoverKind → Bool
  | .x => true
  | .y => false
  | .diagonal => true

def spinCoverDelta : SpinDoubleCoverKind → Bool
  | .x => false
  | .y => true
  | .diagonal => true

theorem spinCoverCharacter_nontrivial (c : SpinDoubleCoverKind) :
    spinCoverEpsilon c = true ∨ spinCoverDelta c = true := by
  cases c <;> simp [spinCoverEpsilon, spinCoverDelta]

theorem spinDoubleCoverEven_mode (c : SpinDoubleCoverKind)
    (a b : ℝ) (p : ℤ × ℤ) :
    spinDoubleCoverEigenvalue c a b
      (spinDoubleCoverParityEquiv c (.inl p)).1
      (spinDoubleCoverParityEquiv c (.inl p)).2 =
      spinHalfEigenvalue a b false false p.1 p.2 := by
  rcases p with ⟨m,n⟩
  obtain ⟨hx,hy,hd⟩ := spinCoverEvenModes_match_original a b m n
  cases c with
  | x => exact hx
  | y => exact hy
  | diagonal => exact hd

theorem spinDoubleCoverOdd_mode (c : SpinDoubleCoverKind)
    (a b : ℝ) (p : ℤ × ℤ) :
    spinDoubleCoverEigenvalue c a b
      (spinDoubleCoverParityEquiv c (.inr p)).1
      (spinDoubleCoverParityEquiv c (.inr p)).2 =
      spinHalfEigenvalue a b (spinCoverEpsilon c)
        (spinCoverDelta c) p.1 p.2 := by
  rcases p with ⟨m,n⟩
  obtain ⟨hx,hy,hd⟩ := spinCoverOddModes_match_original a b m n
  cases c with
  | x => exact hx
  | y => exact hy
  | diagonal => exact hd

def spinDoubleCoverIndexEigenvalue (c : SpinDoubleCoverKind) (a b : ℝ)
    (p : ℤ × ℤ) : ℝ :=
  spinDoubleCoverEigenvalue c a b p.1 p.2


end ArithCoh.Jorgenson.ForwardFlatTorus
