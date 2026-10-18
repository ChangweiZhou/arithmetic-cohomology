module

public import RequestProject.Archimedean.WentworthReverseCanonical53
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Normed.Ring.Units

set_option autoImplicit false

/-!
# W08 (4.24): continuity and blocks of the INVERSE imaginary period matrix

The actual normalized periods of the plumbing family, and the positivity of
Im Omega on the limiting components, are geometric inputs. The finite matrix
inverse and the exact off-diagonal zero limits are proved here. In particular
Im(Omega_t)^{-1} does NOT have a vanishing lower-right block: that block
converges to Im(Omega_minus)^{-1}.

The index type is Fin g_plus ⊕ Fin g_minus, not an implicit identification
with Fin (g_plus + g_minus).
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthReverse

open Filter

/-- Exact inverse of a nonsingular two-block diagonal REAL matrix.
This does not assume the inverse formula as an input. -/
theorem inverse_real_period_blockDiagonal (gp gm : ℕ)
    (P : Matrix (Fin gp) (Fin gp) ℝ)
    (M : Matrix (Fin gm) (Fin gm) ℝ)
    (hP : IsUnit P.det) (hM : IsUnit M.det) :
    (Matrix.fromBlocks P 0 0 M)⁻¹ =
      Matrix.fromBlocks P⁻¹ 0 0 M⁻¹ := by
  apply Matrix.inv_eq_left_inv
  simp [Matrix.fromBlocks_multiply,
    Matrix.nonsing_inv_mul P hP, Matrix.nonsing_inv_mul M hM]

/-- Continuity of finite matrix inversion AT A NONSINGULAR real matrix.
No bound on the inverses of nearby matrices is postulated. -/
theorem inverse_real_period_tendsto {τ : Type*} (F : Filter τ)
    {n : Type*} [Fintype n] [DecidableEq n]
    (P : τ → Matrix n n ℝ) (P0 : Matrix n n ℝ)
    (hP : Tendsto P F (nhds P0))
    (hDet : IsUnit P0.det) :
    Tendsto (fun t => (P t)⁻¹) F (nhds P0⁻¹) := by
  obtain ⟨u, hu⟩ := hDet
  have hScalar : ContinuousAt Ring.inverse P0.det := by
    rw [← hu]
    exact NormedRing.inverse_continuousAt u
  exact (continuousAt_matrix_inv P0 hScalar).tendsto.comp hP

/-- Four exact inverse-block limits from ONE block-diagonal period limit
and nonsingularity of the limiting component imaginary period matrices.
The mixed inverse-period blocks are derived to converge to zero. -/
theorem inverse_real_period_four_blocks
    {τ : Type*} (F : Filter τ) (gp gm : ℕ)
    (P : τ → Matrix (Fin gp ⊕ Fin gm) (Fin gp ⊕ Fin gm) ℝ)
    (Pplus : Matrix (Fin gp) (Fin gp) ℝ)
    (Pminus : Matrix (Fin gm) (Fin gm) ℝ)
    (hPplus : IsUnit Pplus.det)
    (hPminus : IsUnit Pminus.det)
    (hPeriod : Tendsto P F
      (nhds (Matrix.fromBlocks Pplus 0 0 Pminus))) :
    (∀ i j : Fin gp,
      Tendsto (fun t => (P t)⁻¹ (Sum.inl i) (Sum.inl j))
        F (nhds (Pplus⁻¹ i j))) ∧
    (∀ (i : Fin gp) (j : Fin gm),
      Tendsto (fun t => (P t)⁻¹ (Sum.inl i) (Sum.inr j))
        F (nhds 0)) ∧
    (∀ (i : Fin gm) (j : Fin gp),
      Tendsto (fun t => (P t)⁻¹ (Sum.inr i) (Sum.inl j))
        F (nhds 0)) ∧
    (∀ i j : Fin gm,
      Tendsto (fun t => (P t)⁻¹ (Sum.inr i) (Sum.inr j))
        F (nhds (Pminus⁻¹ i j))) := by
  have hDet : IsUnit (Matrix.fromBlocks Pplus 0 0 Pminus).det := by
    rw [Matrix.det_fromBlocks_zero₂₁]
    exact hPplus.mul hPminus
  have hInv := inverse_real_period_tendsto F P
    (Matrix.fromBlocks Pplus 0 0 Pminus) hPeriod hDet
  have hElem (i j : Fin gp ⊕ Fin gm) :
      Tendsto (fun t => (P t)⁻¹ i j) F
        (nhds (((Matrix.fromBlocks Pplus 0 0 Pminus)⁻¹) i j)) := by
    exact ((continuous_apply_apply i j).tendsto _).comp hInv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    simpa [inverse_real_period_blockDiagonal gp gm Pplus Pminus
      hPplus hPminus] using hElem (Sum.inl i) (Sum.inl j)
  · intro i j
    simpa [inverse_real_period_blockDiagonal gp gm Pplus Pminus
      hPplus hPminus] using hElem (Sum.inl i) (Sum.inr j)
  · intro i j
    simpa [inverse_real_period_blockDiagonal gp gm Pplus Pminus
      hPplus hPminus] using hElem (Sum.inr i) (Sum.inl j)
  · intro i j
    simpa [inverse_real_period_blockDiagonal gp gm Pplus Pminus
      hPplus hPminus] using hElem (Sum.inr i) (Sum.inr j)

/-- Imaginary part is continuous entrywise for a complex period matrix. -/
theorem imaginary_period_tendsto
    {τ I : Type*} (F : Filter τ)
    (Omega : τ → Matrix I I ℂ) (Omega0 : Matrix I I ℂ)
    (hOmega : Tendsto Omega F (nhds Omega0)) :
    Tendsto (fun t => (Omega t).map Complex.im) F
      (nhds (Omega0.map Complex.im)) := by
  have hCont : Continuous
      (fun Q : Matrix I I ℂ => Q.map Complex.im) := by
    apply continuous_matrix
    intro i j
    exact Complex.continuous_im.comp (continuous_apply_apply i j)
  exact hCont.continuousAt.tendsto.comp hOmega

/-- The entrywise imaginary part of a complex block-diagonal matrix. -/
theorem imaginary_period_fromBlocks (gp gm : ℕ)
    (OmegaPlus : Matrix (Fin gp) (Fin gp) ℂ)
    (OmegaMinus : Matrix (Fin gm) (Fin gm) ℂ) :
    (Matrix.fromBlocks OmegaPlus 0 0 OmegaMinus).map Complex.im =
      Matrix.fromBlocks (OmegaPlus.map Complex.im) 0 0
        (OmegaMinus.map Complex.im) := by
  ext (i | i) (j | j) <;> simp

/-- The full (4.24) complex period-matrix limit supplies all four
inverse-IMAGINARY-period blocks. Only nonsingularity of the two
limiting imaginary period matrices is required. -/
theorem inverse_imaginary_period_four_blocks
    {τ : Type*} (F : Filter τ) (gp gm : ℕ)
    (Omega : τ → Matrix (Fin gp ⊕ Fin gm) (Fin gp ⊕ Fin gm) ℂ)
    (OmegaPlus : Matrix (Fin gp) (Fin gp) ℂ)
    (OmegaMinus : Matrix (Fin gm) (Fin gm) ℂ)
    (hPlus : IsUnit (OmegaPlus.map Complex.im).det)
    (hMinus : IsUnit (OmegaMinus.map Complex.im).det)
    (hOmega : Tendsto Omega F
      (nhds (Matrix.fromBlocks OmegaPlus 0 0 OmegaMinus))) :
    (∀ i j : Fin gp,
      Tendsto (fun t => ((Omega t).map Complex.im)⁻¹
        (Sum.inl i) (Sum.inl j))
        F (nhds ((OmegaPlus.map Complex.im)⁻¹ i j))) ∧
    (∀ (i : Fin gp) (j : Fin gm),
      Tendsto (fun t => ((Omega t).map Complex.im)⁻¹
        (Sum.inl i) (Sum.inr j))
        F (nhds 0)) ∧
    (∀ (i : Fin gm) (j : Fin gp),
      Tendsto (fun t => ((Omega t).map Complex.im)⁻¹
        (Sum.inr i) (Sum.inl j))
        F (nhds 0)) ∧
    (∀ i j : Fin gm,
      Tendsto (fun t => ((Omega t).map Complex.im)⁻¹
        (Sum.inr i) (Sum.inr j))
        F (nhds ((OmegaMinus.map Complex.im)⁻¹ i j))) := by
  have hImag := imaginary_period_tendsto F Omega
    (Matrix.fromBlocks OmegaPlus 0 0 OmegaMinus) hOmega
  rw [imaginary_period_fromBlocks gp gm OmegaPlus OmegaMinus] at hImag
  exact inverse_real_period_four_blocks F gp gm
    (fun t => (Omega t).map Complex.im)
    (OmegaPlus.map Complex.im) (OmegaMinus.map Complex.im)
    hPlus hMinus hImag

end ArithCoh.Archimedean.WentworthReverse
end
