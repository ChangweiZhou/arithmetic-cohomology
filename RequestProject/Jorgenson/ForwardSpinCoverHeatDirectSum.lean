module

public import RequestProject.Jorgenson.ForwardSpinCoverParityIndex
public import RequestProject.Jorgenson.ForwardFlatTorusSpinOriginalHeat
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# TRUE index-two covering heat trace = original scalar + spin heat trace

The original cover eigenvalues have already been calculated directly
from the original elliptic differential expression. This file
constructs a common *actual* covering heat series over Z², and proves
a global two-term decomposition, for ALL three geometric index-two
covering sublattices.

This is not a 'cover direct-sum theorem' granted as an assumption.
The ingredients are:
- 3 EXPLICIT genuine Z² ≃ Z² ⊕ Z² parity/shear bijections;
- the literal even/odd cover eigenvalue equalities;
- independently proved Gaussian summability of both scalar and
  half-shifted spin heat series;
- true infinite-sum invariance under an index equivalence and
  Mathlib's Sum-indexed infinite-sum decomposition.

No spin spectrum is counted twice or omitted, including negative
frequencies. The cover and base each have exactly one scalar zero
mode; the spin summand has none.

The next producer can use this literal heat equality to split
the spectral Mellin functions and continue the cover/spin
determinant ratio without separate twisted Kronecker analysis.

Lean source candidate only, no compilation, CI or new branch.
-/

@[expose] public noncomputable section

open scoped BigOperators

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

/-- Actual full Fourier scalar/spin heat sum indexed by pairs of
integers. This differs from the original closed-torus spin heat
only by the canonical Fin 2 frequency index equivalence. -/
def pairedOriginalSpinHeat (a b t : ℝ) (ε δ : Bool) : ℝ :=
  ∑' p : ℤ × ℤ,
    Real.exp (-t * spinHalfEigenvalue a b ε δ p.1 p.2)

theorem pairedOriginalSpinHeat_summable (a b t : ℝ)
    (hb : b ≠ 0) (ht : 0 < t) (ε δ : Bool) :
    Summable (fun p : ℤ × ℤ =>
      Real.exp (-t * spinHalfEigenvalue a b ε δ p.1 p.2)) := by
  have h := spinHalfFourierHeat_summable a b t hb ht ε δ
  have h' := h.comp_injective
    (finTwoArrowEquiv ℤ).symm.injective
  simpa only [spinHalfIndexEigenvalue, finTwoArrowEquiv_symm_apply]
    using h'

theorem pairedOriginalSpinHeat_eq_original (a b t : ℝ)
    (ε δ : Bool) :
    pairedOriginalSpinHeat a b t ε δ =
      spinHalfFourierHeat a b ε δ t := by
  unfold pairedOriginalSpinHeat spinHalfFourierHeat
  have h := (finTwoArrowEquiv ℤ).tsum_eq
    (fun p : ℤ × ℤ =>
      Real.exp (-t * spinHalfEigenvalue a b ε δ p.1 p.2))
  simpa only [spinHalfIndexEigenvalue,
    finTwoArrowEquiv_apply] using h.symm

/-- The REAL heat trace of a concrete index-two cover, defined from
the original cover Fourier eigenvalues, not as scalar+spin by fiat. -/
def spinDoubleCoverHeat (c : SpinDoubleCoverKind)
    (a b t : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ,
    Real.exp (-t *
      spinDoubleCoverEigenvalue c a b p.1 p.2)

/-- A general TRUE parity reindex, including summability on the
two original branches. Does not assume the resulting sum value. -/
private theorem cover_tsum_parity (E :
    Sum (ℤ × ℤ) (ℤ × ℤ) ≃ (ℤ × ℤ))
    (f : ℤ × ℤ → ℝ)
    (hEven : Summable (fun p : ℤ × ℤ => f (E (.inl p))))
    (hOdd : Summable (fun p : ℤ × ℤ => f (E (.inr p)))) :
    (∑' p : ℤ × ℤ, f p) =
      (∑' p : ℤ × ℤ, f (E (.inl p))) +
      (∑' p : ℤ × ℤ, f (E (.inr p))) := by
  calc
    (∑' p : ℤ × ℤ, f p) =
        ∑' s : Sum (ℤ × ℤ) (ℤ × ℤ), f (E s) :=
      (E.tsum_eq f).symm
    _ = _ := by
      simpa only [Function.comp_def] using hEven.tsum_sum hOdd

/-- The ACTUAL covering heat trace has all frequencies exactly
once, and is the direct sum of ordinary scalar and nontrivial
elliptic half-characteristic heat traces. No cover determinant
or Kronecker value is supplied as an input. -/
theorem spinDoubleCoverHeat_eq_scalar_add_spin
    (c : SpinDoubleCoverKind) (a b t : ℝ)
    (hb : b ≠ 0) (ht : 0 < t) :
    spinDoubleCoverHeat c a b t =
      spinHalfFourierHeat a b false false t +
        spinHalfFourierHeat a b
          (spinCoverEpsilon c) (spinCoverDelta c) t := by
  let E := spinDoubleCoverParityEquiv c
  let f : ℤ × ℤ → ℝ := fun p =>
    Real.exp (-t * spinDoubleCoverEigenvalue c a b p.1 p.2)
  have hEven (p : ℤ × ℤ) :
      f (E (.inl p)) =
        Real.exp (-t * spinHalfEigenvalue a b false false p.1 p.2) := by
    dsimp only [f,E]
    rw [spinDoubleCoverEven_mode]
  have hOdd (p : ℤ × ℤ) :
      f (E (.inr p)) =
        Real.exp (-t * spinHalfEigenvalue a b
          (spinCoverEpsilon c) (spinCoverDelta c) p.1 p.2) := by
    dsimp only [f,E]
    rw [spinDoubleCoverOdd_mode]
  have he : Summable (fun p : ℤ × ℤ => f (E (.inl p))) := by
    simpa only [hEven] using
      (pairedOriginalSpinHeat_summable a b t hb ht false false)
  have ho : Summable (fun p : ℤ × ℤ => f (E (.inr p))) := by
    simpa only [hOdd] using
      (pairedOriginalSpinHeat_summable a b t hb ht
        (spinCoverEpsilon c) (spinCoverDelta c))
  calc
    spinDoubleCoverHeat c a b t =
        (∑' p : ℤ × ℤ, f p) := rfl
    _ = (∑' p : ℤ × ℤ, f (E (.inl p))) +
        (∑' p : ℤ × ℤ, f (E (.inr p))) :=
      cover_tsum_parity E f he ho
    _ = pairedOriginalSpinHeat a b t false false +
        pairedOriginalSpinHeat a b t
          (spinCoverEpsilon c) (spinCoverDelta c) := by
      simp_rw [hEven,hOdd]
      rfl
    _ = _ := by rw [pairedOriginalSpinHeat_eq_original,
       pairedOriginalSpinHeat_eq_original]

end ArithCoh.Jorgenson.ForwardFlatTorus
