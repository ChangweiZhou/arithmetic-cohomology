module

public import RequestProject.Archimedean.HilbertBasisDiagonalHeat
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Basis-independent spectral heat action on an actual resolvent eigenvector

A self-adjoint bounded operator R with a complete real-eigenvalue Hilbert
basis determines scalar heat action on every eigenvector of R, even if
that eigenvector was produced using a DIFFERENT complete eigenbasis.

The key coefficient-vanishing argument uses self-adjointness, not a
postulated match between index sets or an extra diagonalization.

This module is generic Hilbert-space functional calculus. The subsequent
geometric leaf applies it to the actual constructed compact resolvent
and the actual cA heat operator, retaining every original domain proof.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open scoped Topology InnerProductSpace NNReal

namespace ArithCoh.Archimedean

variable {ι E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The coefficient of R x in its actual complete eigenbasis, derived
from symmetry of the original bounded operator. No abstract diagonal
operator is substituted for R. -/
theorem hilbertBasis_selfAdjoint_realEigen_repr
    (b : HilbertBasis ι ℂ E) (R : E →L[ℂ] E)
    (hR : IsSelfAdjoint R) (μ : ι → ℝ)
    (heig : ∀ i, R (b i) = (μ i : ℂ) • b i)
    (x : E) (i : ι) :
    b.repr (R x) i = (μ i : ℂ) * b.repr x i := by
  calc
    b.repr (R x) i = ⟪b i, R x⟫_ℂ := b.repr_apply_apply (R x) i
    _ = ⟪R (b i), x⟫_ℂ := (hR.isSymmetric (b i) x).symm
    _ = (μ i : ℂ) * b.repr x i := by
      rw [heig i, inner_smul_left, ← b.repr_apply_apply]
      simp

/-- Heat built from one complete eigenbasis acts on ANY real eigenvector
of the same actual self-adjoint R by its spectral heat scalar. The
parameter matching is only a law on EIGENVALUES, not a bijection between
distinct Hilbert-basis indices. -/
theorem hilbertBasisDiagonalHeat_apply_realResolventEigenvector
    (b : HilbertBasis ι ℂ E) (R : E →L[ℂ] E)
    (hR : IsSelfAdjoint R)
    (μ : ι → ℝ) (heig : ∀ i, R (b i) = (μ i : ℂ) • b i)
    (ev : ι → ℝ) (hev : ∀ i, 0 ≤ ev i)
    (μx targetEigen : ℝ) (hcompat : ∀ i, μ i = μx → ev i = targetEigen)
    (x : E) (hx : R x = (μx : ℂ) • x) (t : ℝ≥0) :
    hilbertBasisDiagonalHeat b ev hev t x =
      (Real.exp (-(t : ℝ) * targetEigen) : ℂ) • x := by
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [hilbertBasisDiagonalHeat_repr, map_smul]
  change (Real.exp (-(t : ℝ) * ev i) : ℂ) * b.repr x i =
    (Real.exp (-(t : ℝ) * targetEigen) : ℂ) * b.repr x i
  by_cases hμ : μ i = μx
  · rw [hcompat i hμ]
  · have hmul :
        (μ i : ℂ) * b.repr x i = (μx : ℂ) * b.repr x i := by
      calc
        _ = b.repr (R x) i :=
          (hilbertBasis_selfAdjoint_realEigen_repr b R hR μ heig x i).symm
        _ = b.repr ((μx : ℂ) • x) i :=
          congrArg (fun v : E => b.repr v i) hx
        _ = _ := by rw [map_smul]; rfl
    have hμne : (μ i : ℂ) - (μx : ℂ) ≠ 0 := by
      intro hz
      exact hμ (Complex.ofReal_injective (sub_eq_zero.mp hz))
    have hzero : b.repr x i = 0 := by
      have hh : ((μ i : ℂ) - (μx : ℂ)) * b.repr x i = 0 := by
        rw [sub_mul, sub_eq_zero]
        exact hmul
      exact (mul_eq_zero.mp hh).resolve_left hμne
    rw [hzero]
    simp

end ArithCoh.Archimedean
