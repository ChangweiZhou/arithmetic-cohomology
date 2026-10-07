import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
open scoped ComplexOrder
namespace ArithCoh.Parshin.PrymSeparating

variable {k r : ℕ}

def adaptedSourceGram (K : Matrix (Fin k) (Fin k) ℂ)
    (C : Matrix (Fin k) (Fin r) ℂ) (T : Matrix (Fin r) (Fin r) ℂ) :=
  Matrix.fromBlocks K C C.conjTranspose T

def schurQuotientGram (K : Matrix (Fin k) (Fin k) ℂ)
    (C : Matrix (Fin k) (Fin r) ℂ) (T : Matrix (Fin r) (Fin r) ℂ) :=
  T-C.conjTranspose*K⁻¹*C

/-- Kernel-first determinant factorization for actual block Gram matrices.
The target quotient Gram is computed by the Schur complement. -/
theorem adapted_source_determinant (K : Matrix (Fin k) (Fin k) ℂ)
    (C : Matrix (Fin k) (Fin r) ℂ) (T : Matrix (Fin r) (Fin r) ℂ)
    (hK : IsUnit K) :
    (adaptedSourceGram K C T).det=K.det*(schurQuotientGram K C T).det := by
  letI := hK.invertible
  simpa only [adaptedSourceGram,schurQuotientGram,Matrix.invOf_eq_nonsing_inv] using
    Matrix.det_fromBlocks₁₁ K C C.conjTranspose T

/-- Actual projection onto target coordinates; its kernel consists of the
first k coordinates in this kernel-first frame. -/
def targetProjection : Matrix (Fin r) (Fin k ⊕ Fin r) ℂ := Matrix.fromCols 0 1

/-- The computed Schur matrix is the inverse of the actual quotient cometric.
This identifies the determinant factor with the quotient, not a free ledger. -/
theorem projection_cometric_schur (K : Matrix (Fin k) (Fin k) ℂ)
    (C : Matrix (Fin k) (Fin r) ℂ) (T : Matrix (Fin r) (Fin r) ℂ)
    (hK : IsUnit K) (hS : IsUnit (schurQuotientGram K C T)) :
    targetProjection*(adaptedSourceGram K C T)⁻¹*targetProjection.conjTranspose =
      (schurQuotientGram K C T)⁻¹ := by
  letI := hK.invertible
  letI : Invertible (T-C.conjTranspose*⅟K*C) := by
    simpa only [Matrix.invOf_eq_nonsing_inv,schurQuotientGram] using hS.invertible
  letI := Matrix.fromBlocks₁₁Invertible K C C.conjTranspose T
  have hi := Matrix.invOf_fromBlocks₁₁_eq K C C.conjTranspose T
  simp only [Matrix.invOf_eq_nonsing_inv] at hi
  simp only [targetProjection,adaptedSourceGram]
  rw [hi]
  simp [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
    Matrix.fromCols_mul_fromBlocks,Matrix.fromCols_mul_fromRows,schurQuotientGram]

end ArithCoh.Parshin.PrymSeparating
