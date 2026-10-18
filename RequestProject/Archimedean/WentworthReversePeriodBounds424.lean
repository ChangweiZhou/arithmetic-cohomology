module

public import RequestProject.Archimedean.WentworthReverseRiemannBilinear
public import Mathlib.Analysis.Matrix.Normed

set_option autoImplicit false

/-!
# W08 (4.24): inverse-period bounds are a CONSEQUENCE of convergence

The old DCT producer required an eventual bound K on each of four
blocks of (Im Omega_t)^{-1}. Matrix inversion continuity at an
invertible block limit proves a COMMON K automatically.

The lower-right block has a nonzero limit; it is bounded rather
than discarded. This module proves the bound on the exact combined
matrix and then specializes it to the four block coefficients.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthReverse

open Filter
open scoped Matrix.Norms.Elementwise

/-- No independent matrix-norm bound is needed once the real matrices
converge and the limiting matrix has invertible determinant.
Even when the domain filter is not countably generated, the norm
of the inverse is eventually at most norm(P0^{-1}) + 1. -/
theorem period_inverse_eventually_bounded
    {τ n : Type*} [Fintype n] [DecidableEq n]
    (F : Filter τ)
    (P : τ → Matrix n n ℝ) (P0 : Matrix n n ℝ)
    (hP : Tendsto P F (nhds P0))
    (hDet : IsUnit P0.det) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ t in F, ∀ i j : n, |(P t)⁻¹ i j| ≤ K := by
  have hInv : Tendsto (fun t => (P t)⁻¹) F (nhds P0⁻¹) :=
    inverse_real_period_tendsto F P P0 hP hDet
  have hNorm : Tendsto (fun t => ‖(P t)⁻¹‖) F (nhds ‖P0⁻¹‖) :=
    (continuous_norm.tendsto _).comp hInv
  let K : ℝ := ‖P0⁻¹‖ + 1
  have hUpper : ∀ᶠ t in F, ‖(P t)⁻¹‖ < K :=
    hNorm.eventually (eventually_lt_nhds (by dsimp [K]; linarith))
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  filter_upwards [hUpper] with t ht i j
  have hEntry : ‖(P t)⁻¹ i j‖ ≤ ‖(P t)⁻¹‖ :=
    Matrix.norm_entry_le_entrywise_sup_norm ((P t)⁻¹)
  simpa only [Real.norm_eq_abs] using hEntry.trans ht.le

/-- From genuine complex-period block-diagonal convergence and
positive definite imaginary period matrices, every one of the four
inverse-period blocks has the SAME eventual entrywise bound K.
This eliminates the independent K hypothesis of the DCT producer. -/
theorem inverse_imaginary_period_four_blocks_eventually_bounded
    {τ : Type*} (F : Filter τ) (gp gm : ℕ)
    (Omega : τ → Matrix (Fin gp ⊕ Fin gm) (Fin gp ⊕ Fin gm) ℂ)
    (OmegaPlus : Matrix (Fin gp) (Fin gp) ℂ)
    (OmegaMinus : Matrix (Fin gm) (Fin gm) ℂ)
    (hPlus : (OmegaPlus.map Complex.im).PosDef)
    (hMinus : (OmegaMinus.map Complex.im).PosDef)
    (hOmega : Tendsto Omega F
      (nhds (Matrix.fromBlocks OmegaPlus 0 0 OmegaMinus))) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ᶠ t in F, ∀ (i j : Fin gp),
        |((Omega t).map Complex.im)⁻¹ (Sum.inl i) (Sum.inl j)| ≤ K) ∧
      (∀ᶠ t in F, ∀ (i : Fin gp) (j : Fin gm),
        |((Omega t).map Complex.im)⁻¹ (Sum.inl i) (Sum.inr j)| ≤ K) ∧
      (∀ᶠ t in F, ∀ (i : Fin gm) (j : Fin gp),
        |((Omega t).map Complex.im)⁻¹ (Sum.inr i) (Sum.inl j)| ≤ K) ∧
      (∀ᶠ t in F, ∀ (i j : Fin gm),
        |((Omega t).map Complex.im)⁻¹ (Sum.inr i) (Sum.inr j)| ≤ K) := by
  have hImag := imaginary_period_tendsto F Omega
    (Matrix.fromBlocks OmegaPlus 0 0 OmegaMinus) hOmega
  rw [imaginary_period_fromBlocks gp gm OmegaPlus OmegaMinus] at hImag
  have hDet : IsUnit
      (Matrix.fromBlocks (OmegaPlus.map Complex.im) 0 0
        (OmegaMinus.map Complex.im)).det := by
    rw [Matrix.det_fromBlocks_zero₂₁]
    exact (period_imaginary_det_isUnit _ hPlus).mul
      (period_imaginary_det_isUnit _ hMinus)
  obtain ⟨K, hK, hBound⟩ := period_inverse_eventually_bounded F
    (fun t => (Omega t).map Complex.im)
    (Matrix.fromBlocks (OmegaPlus.map Complex.im) 0 0
      (OmegaMinus.map Complex.im)) hImag hDet
  refine ⟨K, hK, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hBound] with t ht i j
    exact ht (Sum.inl i) (Sum.inl j)
  · filter_upwards [hBound] with t ht i j
    exact ht (Sum.inl i) (Sum.inr j)
  · filter_upwards [hBound] with t ht i j
    exact ht (Sum.inr i) (Sum.inl j)
  · filter_upwards [hBound] with t ht i j
    exact ht (Sum.inr i) (Sum.inr j)

end ArithCoh.Archimedean.WentworthReverse
end
