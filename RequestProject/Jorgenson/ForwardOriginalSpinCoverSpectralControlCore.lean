module

public import RequestProject.Jorgenson.ForwardOriginalSpinCoverIndexCore
public import RequestProject.Jorgenson.ForwardOriginalSpinCoverHeatDirectSumCore
public import RequestProject.Jorgenson.ForwardOriginalSpinCoverTwoTermCore
public import RequestProject.Jorgenson.ForwardHeatSpectralControlCore
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Original index-two cover: heat summability and spectral control (checked core)

Narrow core for the two declarations of
`ForwardSpinCoverSpectralControl`, whose original proofs referred to an
undefined `coverEigen`. Statements are unchanged; only the proofs are new.

* `spinDoubleCoverHeat_summable`: Gaussian summability of the genuine
  cover eigenvalues at every positive time, assembled from the scalar and
  spin summability through the parity equivalence of the cover index.
* `spinDoubleCoverSpectralControl`: the `SpectralControl` package of the
  cover eigenvalues, with growth constant derived from the two-term heat
  estimate `spinDoubleCoverHeat_twoTerm`.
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
    simp only [f, E, spinDoubleCoverIndexEigenvalue]
    rw [spinDoubleCoverEven_mode]
  have ho (p : ℤ × ℤ) :
      f (E (.inr p)) =
        Real.exp (-t * spinHalfEigenvalue a b
          (spinCoverEpsilon c) (spinCoverDelta c) p.1 p.2) := by
    simp only [f, E, spinDoubleCoverIndexEigenvalue]
    rw [spinDoubleCoverOdd_mode]
  have hEven : Summable ((f ∘ E) ∘ Sum.inl) := by
    have h := pairedOriginalSpinHeat_summable a b t hb ht false false
    exact h.congr (fun p => (he p).symm)
  have hOdd : Summable ((f ∘ E) ∘ Sum.inr) := by
    have h := pairedOriginalSpinHeat_summable a b t hb ht
      (spinCoverEpsilon c) (spinCoverDelta c)
    exact h.congr (fun p => (ho p).symm)
  have hSum : Summable (f ∘ E) := Summable.sum (f ∘ E) hEven hOdd
  exact (Equiv.summable_iff E).mp hSum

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
  growth_nonneg := by
    have hK : 0 ≤ originalSpinHeatErrorConstant a b :=
      originalSpinHeatErrorConstant_nonneg a b hb
    have hL : 0 ≤ b/(4*Real.pi) := by positivity
    linarith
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
    have hsplit : (2*(b/(4*Real.pi)+originalSpinHeatErrorConstant a b))/t =
        (2*(b/(4*Real.pi)))/t + 2*originalSpinHeatErrorConstant a b/t := by
      ring
    rw [hsplit]
    linarith [hUpper, hsum]

end ArithCoh.Jorgenson.ForwardFlatTorus
