module

public import RequestProject.Archimedean.WentworthReversePeriodInverse424
public import Mathlib.Analysis.Matrix.PosDef

set_option autoImplicit false

/-!
# W08 Riemann bilinear positivity -> invertible limiting Im Omega

For any compact Riemann surface, the imaginary part of the normalized
period matrix is positive definite by the Riemann bilinear relations.
The actual proof of that analytic-geometric fact is NOT claimed here.
Given genuine positive-definite period data, however, their
nonsingularity is derived from the Mathlib positive determinant theorem.

This removes an otherwise redundant isUnit(det) premise from the
finite inverse-block producer.
-/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthReverse

/-- Real positive definiteness implies the determinant is a unit. -/
theorem period_imaginary_det_isUnit {n : Type*}
    [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) (hP : P.PosDef) : IsUnit P.det :=
  isUnit_iff_ne_zero.mpr (ne_of_gt hP.det_pos)

/-- The exact four inverse imaginary-period limits, assuming only
Riemann-bilinear positive definiteness of the two limiting matrices
and the complex block-diagonal degeneration of Omega_t. -/
theorem inverse_imaginary_period_blocks_of_posDef
    {τ : Type*} (F : Filter τ) (gp gm : ℕ)
    (Omega : τ → Matrix (Fin gp ⊕ Fin gm) (Fin gp ⊕ Fin gm) ℂ)
    (OmegaPlus : Matrix (Fin gp) (Fin gp) ℂ)
    (OmegaMinus : Matrix (Fin gm) (Fin gm) ℂ)
    (hPlus : (OmegaPlus.map Complex.im).PosDef)
    (hMinus : (OmegaMinus.map Complex.im).PosDef)
    (hOmega : Filter.Tendsto Omega F
      (nhds (Matrix.fromBlocks OmegaPlus 0 0 OmegaMinus))) :
    (∀ i j : Fin gp,
      Filter.Tendsto (fun t => ((Omega t).map Complex.im)⁻¹
        (Sum.inl i) (Sum.inl j))
        F (nhds ((OmegaPlus.map Complex.im)⁻¹ i j))) ∧
    (∀ (i : Fin gp) (j : Fin gm),
      Filter.Tendsto (fun t => ((Omega t).map Complex.im)⁻¹
        (Sum.inl i) (Sum.inr j)) F (nhds 0)) ∧
    (∀ (i : Fin gm) (j : Fin gp),
      Filter.Tendsto (fun t => ((Omega t).map Complex.im)⁻¹
        (Sum.inr i) (Sum.inl j)) F (nhds 0)) ∧
    (∀ i j : Fin gm,
      Filter.Tendsto (fun t => ((Omega t).map Complex.im)⁻¹
        (Sum.inr i) (Sum.inr j))
        F (nhds ((OmegaMinus.map Complex.im)⁻¹ i j))) := by
  exact inverse_imaginary_period_four_blocks F gp gm
    Omega OmegaPlus OmegaMinus
    (period_imaginary_det_isUnit _ hPlus)
    (period_imaginary_det_isUnit _ hMinus) hOmega

end ArithCoh.Archimedean.WentworthReverse
end
