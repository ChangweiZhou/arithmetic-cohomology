module

public import RequestProject.Jorgenson.ForwardOriginalSpinCoverZeroModeCore
public import RequestProject.Jorgenson.ForwardOriginalSpinCoverTwoTermCore

/- Compatibility facade: this entire module is explicitly uncompiled.
The moved declarations are reexported from narrow cores whose validation
belongs to separate source-bound receipts. Original imports and all unmoved
bytes are preserved; retained historical commentary and remaining proof
bodies are not newly validated here. -/

public import RequestProject.Jorgenson.ForwardSpinCoverIndexCore

public import RequestProject.Jorgenson.ForwardSpinCoverHeatDirectSum
public import RequestProject.Jorgenson.ForwardSpinEllipticHeatTwoTerm
public import RequestProject.Jorgenson.ForwardHeatZetaInterface
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Original index-two elliptic covering heat and spectral control

The full x/y/diagonal covering heat functions were defined from
the original Fourier eigenvalues. Their exact equality with scalar
plus the corresponding half-spin heat trace has already been proved
by a FULL parity/shear index equivalence and absolute Gaussian
summability, without assuming any determinant identity.

The following now supplies:
  * genuine cover-lattice Gaussian summability (all Z² modes);
  * the precise SINGLE scalar harmonic zero mode;
  * true two-term heat expansion
      H_cover(t) = 2*b/(4*pi*t) + O(t),
    with *zero constant term* and a derived error bound;
  * SpectralControl of the genuine cover eigenvalues for Mellin zeta.

The spin heat summand has no zero mode by its actual half-shift gap.
The cover's area is twice the base area, exactly accounting for the
factor of two in the t^-1 heat coefficient.

No compilation, CI, new branch, or target-valued hypothesis.
-/

@[expose] public noncomputable section

open Set
open ArithCoh.Jorgenson.ForwardHeatZeta
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- Every covering frequency is genuinely summable at every
positive time. The proof uses the independently proved scalar
and spin Gaussian summability, assembled through the true
global covering-index equivalence. -/
theorem spinDoubleCoverHeat_summable
    (c : SpinDoubleCoverKind) (a b t : ℝ)
    (hb : b ≠ 0) (ht : 0 < t) :
    Summable (fun p : ℤ × ℤ =>
      Real.exp (-t * spinDoubleCoverIndexEigenvalue c a b p)) := by
  let E := spinDoubleCoverParityEquiv c
  let f : ℤ × ℤ → ℝ := fun p =>
    Real.exp (-t * spinDoubleCoverIndexEigenvalue c a b p)
  have he (p : ℤ × ℤ) :
      f (E (.inl p)) =
        Real.exp (-t * spinHalfEigenvalue a b false false p.1 p.2) := by
    dsimp [f,coverEigen,E]
    rw [spinDoubleCoverEven_mode]
  have ho (p : ℤ × ℤ) :
      f (E (.inr p)) =
        Real.exp (-t * spinHalfEigenvalue a b
          (spinCoverEpsilon c) (spinCoverDelta c) p.1 p.2) := by
    dsimp [f,coverEigen,E]
    rw [spinDoubleCoverOdd_mode]
  have hEven : Summable (fun p : ℤ × ℤ => f (E (.inl p))) := by
    simpa only [he] using
      (pairedOriginalSpinHeat_summable a b t hb ht false false)
  have hOdd : Summable (fun p : ℤ × ℤ => f (E (.inr p))) := by
    simpa only [ho] using
      (pairedOriginalSpinHeat_summable a b t hb ht
        (spinCoverEpsilon c) (spinCoverDelta c))
  have hSum : Summable (fun s : Sum (ℤ × ℤ) (ℤ × ℤ) =>
      f (E s)) :=
    Summable.sum (fun s : Sum (ℤ × ℤ) (ℤ × ℤ) => f (E s))
      hEven hOdd
  have hOriginal := hSum.comp_injective E.symm.injective
  simpa only [Function.comp_def, E.symm_apply_apply] using hOriginal

/-- All cover spectral-control fields are DERIVED from the literal
Fourier eigenvalues and the actual two-term heat estimate. -/
def spinDoubleCoverSpectralControl
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    SpectralControl (spinDoubleCoverIndexEigenvalue c a b) where
  eigenvalue_nonneg := fun p => by
    rcases p with ⟨r,n⟩
    cases c <;> exact flatTorusEigenvalue_nonneg a b _ _
  heat_summable := fun t ht =>
    spinDoubleCoverHeat_summable c a b t hb.ne' ht
  time := 1
  time_pos := zero_lt_one
  growth := 2*(b/(4*Real.pi)+originalSpinHeatErrorConstant a b)
  growth_nonneg := by positivity
  trace_le := fun t ht ht1 => by
    have h := spinDoubleCoverHeat_twoTerm c a b t hb ht ht1
    have hUpper :=
      (abs_le.mp h).2
    have hK : 0 ≤ originalSpinHeatErrorConstant a b :=
      originalSpinHeatErrorConstant_nonneg a b hb
    have ht2 : t^2 ≤ 1 := by nlinarith
    have hsum : 2*originalSpinHeatErrorConstant a b*t ≤
        2*originalSpinHeatErrorConstant a b/t := by
      apply (le_div_iff₀ ht).mpr
      nlinarith [mul_le_mul_of_nonneg_left ht2 hK]
    change spinDoubleCoverHeat c a b t ≤
      (2*(b/(4*Real.pi)+originalSpinHeatErrorConstant a b))/t
    nlinarith [hUpper,hsum]


end ArithCoh.Jorgenson.ForwardFlatTorus
