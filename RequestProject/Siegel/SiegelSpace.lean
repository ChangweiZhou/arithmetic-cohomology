import Mathlib

/-! # The Siegel upper half-space and the symplectic action: definitions

Part of the Koecher-principle development for Faltings 1984, §6 (rows N05, N06; see
docs/FALTINGS_NOETHER_MODULI_ROWS.md, section "K").

* `siegelSpace g = 𝔥_g`: symmetric complex `g × g` matrices with positive definite imaginary
  part.
* `siegelAct M Z = (AZ + B)(CZ + D)⁻¹` for a real `2g × 2g` matrix `M = (A B; C D)`.
* `siegel_sp_blocks`: block identities of `M ∈ Matrix.symplecticGroup (Fin g) ℝ`.
* `siegel_num_den_transpose`, `siegel_num_den_conj`: the two identities
  `(AZ+B)ᵀ(CZ+D) = (CZ+D)ᵀ(AZ+B)` and `(CZ+D)ᴴ(AZ+B) - (AZ+B)ᴴ(CZ+D) = Z - Zᴴ`.
-/

open Matrix Complex
open scoped ComplexOrder

noncomputable section
namespace ArithCoh.Siegel

variable {g : ℕ}

/-- The Siegel upper half-space `𝔥_g`: symmetric complex `g × g` matrices with positive
definite imaginary part. -/
def siegelSpace (g : ℕ) : Set (Matrix (Fin g) (Fin g) ℂ) :=
  {Z | Zᵀ = Z ∧ (Z.map Complex.im).PosDef}

/-- Cast of a real matrix to a complex one. -/
abbrev siegelCast {m n : Type} (M : Matrix m n ℝ) : Matrix m n ℂ := M.map (Complex.ofReal)

/-- Real positive definite matrices stay positive definite over `ℂ`. -/
theorem siegelCast_posDef {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    (siegelCast Y).PosDef := by
  classical
  set_option linter.deprecated false in
  obtain ⟨B, hB, rfl⟩ := Matrix.posDef_iff_eq_conjTranspose_mul_self.mp hY
  have hcast : siegelCast (Bᴴ * B) = (siegelCast B)ᴴ * siegelCast B := by
    ext i j
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hcast]
  apply PosDef.conjTranspose_mul_self
  have hdet : (siegelCast B).det ≠ 0 := by
    have h := RingHom.map_det Complex.ofRealHom B
    change ((B.det : ℝ) : ℂ) = (B.map Complex.ofReal).det at h
    rw [siegelCast, ← h]
    exact_mod_cast ((Matrix.isUnit_iff_isUnit_det B).mp hB).ne_zero
  exact Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))


/-- Real `2g × 2g` matrices, in `(A B; C D)` block form. -/
abbrev SiegelMat (g : ℕ) : Type := Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ

/-- Block identities of a real symplectic matrix (convention of `Matrix.symplecticGroup`). -/
theorem siegel_sp_blocks {M : SiegelMat g} (hM : M ∈ symplecticGroup (Fin g) ℝ) :
    M.toBlocks₂₁ᵀ * M.toBlocks₁₁ = M.toBlocks₁₁ᵀ * M.toBlocks₂₁ ∧
    M.toBlocks₂₂ᵀ * M.toBlocks₁₂ = M.toBlocks₁₂ᵀ * M.toBlocks₂₂ ∧
    M.toBlocks₁₁ᵀ * M.toBlocks₂₂ - M.toBlocks₂₁ᵀ * M.toBlocks₁₂ = 1 := by
  have h := (SymplecticGroup.mem_iff').mp hM
  rw [← fromBlocks_toBlocks M] at h
  simp only [J, fromBlocks_transpose, fromBlocks_multiply] at h
  have h' := Matrix.fromBlocks_inj.mp h
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero,
    Matrix.neg_mul] at h'
  obtain ⟨h1, h2, h3, h4⟩ := h'
  refine ⟨?_, ?_, ?_⟩
  · have := h1; rw [← sub_eq_zero] at this ⊢
    rw [← this]; abel
  · have := h4; rw [← sub_eq_zero] at this ⊢
    rw [← this]; abel
  · have := h2
    rw [← neg_inj, ← this]; abel


theorem siegelCast_mul {l m n : Type} [Fintype m] (M : Matrix l m ℝ) (N : Matrix m n ℝ) :
    siegelCast (M * N) = siegelCast M * siegelCast N := by
  ext i j; simp [Matrix.mul_apply]

theorem siegelCast_transpose {m n : Type} (M : Matrix m n ℝ) :
    siegelCast Mᵀ = (siegelCast M)ᵀ := by
  ext i j; simp

theorem siegelCast_conjTranspose {m n : Type} (M : Matrix m n ℝ) :
    (siegelCast M)ᴴ = (siegelCast M)ᵀ := by
  ext i j; simp

theorem siegelCast_sub {m n : Type} (M N : Matrix m n ℝ) :
    siegelCast (M - N) = siegelCast M - siegelCast N := by
  ext i j; simp

theorem siegelCast_one : siegelCast (1 : Matrix (Fin g) (Fin g) ℝ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]

/-- Numerator `AZ + B` of the Siegel action. -/
def siegelNum (M : SiegelMat g) (Z : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  siegelCast M.toBlocks₁₁ * Z + siegelCast M.toBlocks₁₂

/-- Denominator `CZ + D` of the Siegel action. -/
def siegelDen (M : SiegelMat g) (Z : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  siegelCast M.toBlocks₂₁ * Z + siegelCast M.toBlocks₂₂

/-- The Siegel action `M · Z = (AZ + B)(CZ + D)⁻¹`. -/
def siegelAct (M : SiegelMat g) (Z : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  siegelNum M Z * (siegelDen M Z)⁻¹

theorem siegel_num_den_transpose {M : SiegelMat g} (hM : M ∈ symplecticGroup (Fin g) ℝ)
    {Z : Matrix (Fin g) (Fin g) ℂ} (hZ : Zᵀ = Z) :
    (siegelNum M Z)ᵀ * siegelDen M Z = (siegelDen M Z)ᵀ * siegelNum M Z := by
  obtain ⟨h1, h2, h3⟩ := siegel_sp_blocks hM
  have e1 := congrArg siegelCast h1
  have e2 := congrArg siegelCast h2
  have e3 := congrArg siegelCast h3
  simp only [siegelCast_mul, siegelCast_transpose, siegelCast_sub, siegelCast_one] at e1 e2 e3
  set a := siegelCast M.toBlocks₁₁
  set b := siegelCast M.toBlocks₁₂
  set c := siegelCast M.toBlocks₂₁
  set d := siegelCast M.toBlocks₂₂
  have e3' : dᵀ * a - bᵀ * c = 1 := by
    have := congrArg Matrix.transpose e3
    simpa [Matrix.transpose_sub, Matrix.transpose_mul] using this
  simp only [siegelNum, siegelDen, Matrix.transpose_add, Matrix.transpose_mul, hZ]
  have : (Z * aᵀ + bᵀ) * (c * Z + d) - (Z * cᵀ + dᵀ) * (a * Z + b) =
      Z * (aᵀ * c - cᵀ * a) * Z + Z * (aᵀ * d - cᵀ * b) - (dᵀ * a - bᵀ * c) * Z
        + (bᵀ * d - dᵀ * b) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [← sub_eq_zero, this, e1, e3, e3', e2]
  simp

theorem siegel_num_den_conj {M : SiegelMat g} (hM : M ∈ symplecticGroup (Fin g) ℝ)
    (Z : Matrix (Fin g) (Fin g) ℂ) :
    (siegelDen M Z)ᴴ * siegelNum M Z - (siegelNum M Z)ᴴ * siegelDen M Z = Z - Zᴴ := by
  obtain ⟨h1, h2, h3⟩ := siegel_sp_blocks hM
  have e1 := congrArg siegelCast h1
  have e2 := congrArg siegelCast h2
  have e3 := congrArg siegelCast h3
  simp only [siegelCast_mul, siegelCast_transpose, siegelCast_sub, siegelCast_one] at e1 e2 e3
  have e3' : (siegelCast M.toBlocks₂₂)ᵀ * siegelCast M.toBlocks₁₁ -
      (siegelCast M.toBlocks₁₂)ᵀ * siegelCast M.toBlocks₂₁ = 1 := by
    have := congrArg Matrix.transpose e3
    simpa [Matrix.transpose_sub, Matrix.transpose_mul] using this
  simp only [siegelNum, siegelDen, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    siegelCast_conjTranspose]
  set a := siegelCast M.toBlocks₁₁
  set b := siegelCast M.toBlocks₁₂
  set c := siegelCast M.toBlocks₂₁
  set d := siegelCast M.toBlocks₂₂
  have : (Zᴴ * cᵀ + dᵀ) * (a * Z + b) - (Zᴴ * aᵀ + bᵀ) * (c * Z + d) =
      Zᴴ * (cᵀ * a - aᵀ * c) * Z + Zᴴ * (cᵀ * b - aᵀ * d) + (dᵀ * a - bᵀ * c) * Z
        + (dᵀ * b - bᵀ * d) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [this, e1, e3', e2]
  have h3n : cᵀ * b - aᵀ * d = -1 := by rw [← e3]; abel
  rw [h3n]
  simp only [sub_self, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, Matrix.mul_neg,
    Matrix.mul_one, Matrix.one_mul]
  abel

end ArithCoh.Siegel
