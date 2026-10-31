import RequestProject.Siegel.SiegelRatio

/-! # Explicit elements: translations and `diag(U, U'ᵀ)`

* `siegelTransR B = (1 B; 0 1)` acts by `Z ↦ Z + B`; in `Γ_g(N)` for symmetric `B ≡ 0 (N)`;
* `siegelRotR U U' = diag(U, U'ᵀ)` (`U U' = 1`) acts by `Z ↦ U Z Uᵀ`; in `Γ_g(N)` for
  `U ≡ U' ≡ 1 (N)`.
-/

open Matrix Complex

noncomputable section
namespace ArithCoh.Siegel

variable {g : ℕ}

section Generic

variable {R : Type} [CommRing R]

/-- The translation `(1 B; 0 1)`. -/
def siegelTransR (B : Matrix (Fin g) (Fin g) R) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R :=
  fromBlocks 1 B 0 1

/-- `diag(U, U'ᵀ)` (with `U U' = 1`), acting by `Z ↦ U Z Uᵀ`. -/
def siegelRotR (U U' : Matrix (Fin g) (Fin g) R) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R :=
  fromBlocks U 0 0 U'ᵀ

theorem siegelTransR_mem {B : Matrix (Fin g) (Fin g) R} (hB : Bᵀ = B) :
    siegelTransR B ∈ symplecticGroup (Fin g) R := by
  rw [SymplecticGroup.mem_iff]
  simp only [siegelTransR, J, fromBlocks_transpose, fromBlocks_multiply, hB]
  simp

theorem siegelRotR_mem {U U' : Matrix (Fin g) (Fin g) R} (hU : U * U' = 1) :
    siegelRotR U U' ∈ symplecticGroup (Fin g) R := by
  rw [SymplecticGroup.mem_iff]
  simp only [siegelRotR, J, fromBlocks_transpose, fromBlocks_multiply, transpose_transpose]
  simp [hU, ← Matrix.transpose_mul]

end Generic

theorem siegelIntCast_transR (B : Matrix (Fin g) (Fin g) ℤ) :
    siegelIntCast (siegelTransR B) = siegelTransR (B.map (Int.cast : ℤ → ℝ)) := by
  simp only [siegelTransR, siegelIntCast, RingHom.mapMatrix_apply, fromBlocks_map]
  congr 1 <;> ext i j <;> by_cases h : i = j <;> simp [h, Matrix.one_apply]

theorem siegelIntCast_rotR (U U' : Matrix (Fin g) (Fin g) ℤ) :
    siegelIntCast (siegelRotR U U') =
      siegelRotR (U.map (Int.cast : ℤ → ℝ)) (U'.map (Int.cast : ℤ → ℝ)) := by
  simp only [siegelRotR, siegelIntCast, RingHom.mapMatrix_apply, fromBlocks_map]
  congr 1 <;> ext i j <;> simp

theorem siegelAct_transR (B : Matrix (Fin g) (Fin g) ℝ) (Z : Matrix (Fin g) (Fin g) ℂ) :
    siegelAct (siegelTransR B) Z = Z + siegelCast B := by
  simp only [siegelAct, siegelNum, siegelDen, siegelTransR, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, siegelCast_one]
  simp [siegelCast]

theorem siegelAct_rotR {A A' : Matrix (Fin g) (Fin g) ℝ} (hA : A * A' = 1)
    (Z : Matrix (Fin g) (Fin g) ℂ) :
    siegelAct (siegelRotR A A') Z = siegelCast A * Z * (siegelCast A)ᵀ := by
  have hA' : A' * A = 1 := mul_eq_one_comm.mp hA
  have hinv : (siegelCast A'ᵀ)⁻¹ = (siegelCast A)ᵀ := by
    apply Matrix.inv_eq_left_inv
    rw [← siegelCast_transpose, ← siegelCast_mul, ← Matrix.transpose_mul, hA',
      Matrix.transpose_one, siegelCast_one]
  simp only [siegelAct, siegelNum, siegelDen, siegelRotR, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  have h0 : siegelCast (0 : Matrix (Fin g) (Fin g) ℝ) = 0 := by ext; simp
  rw [h0, Matrix.zero_mul, zero_add, add_zero, hinv]

/-- Integer translations by `N`-divisible symmetric matrices lie in `Γ_g(N)`. -/
theorem siegelTransR_mem_gamma {N : ℕ} {B : Matrix (Fin g) (Fin g) ℤ} (hB : Bᵀ = B)
    (hN : ∀ i j, (N : ℤ) ∣ B i j) : siegelTransR B ∈ siegelGamma g N := by
  refine ⟨siegelTransR_mem hB, fun a b => ?_⟩
  rcases a with a | a <;> rcases b with b | b <;>
    simp [siegelTransR, fromBlocks, Matrix.one_apply, hN]

/-- Integer `diag(U, U'ᵀ)` with `U ≡ U' ≡ 1 (mod N)` lies in `Γ_g(N)`. -/
theorem siegelRotR_mem_gamma {N : ℕ} {U U' : Matrix (Fin g) (Fin g) ℤ} (hU : U * U' = 1)
    (h₁ : ∀ i j, (N : ℤ) ∣ U i j - (1 : Matrix (Fin g) (Fin g) ℤ) i j)
    (h₂ : ∀ i j, (N : ℤ) ∣ U' i j - (1 : Matrix (Fin g) (Fin g) ℤ) i j) :
    siegelRotR U U' ∈ siegelGamma g N := by
  refine ⟨siegelRotR_mem hU, fun a b => ?_⟩
  rcases a with a | a <;> rcases b with b | b
  · simpa [siegelRotR, fromBlocks, Matrix.one_apply] using h₁ a b
  · simp [siegelRotR, fromBlocks]
  · simp [siegelRotR, fromBlocks]
  · have := h₂ b a
    simp only [siegelRotR, fromBlocks_apply₂₂, transpose_apply]
    by_cases h : a = b
    · subst h; simpa [Matrix.one_apply] using this
    · simpa [Matrix.one_apply, h, Ne.symm h] using this

end ArithCoh.Siegel
