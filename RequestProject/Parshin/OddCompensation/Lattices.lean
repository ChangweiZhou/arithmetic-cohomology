module
public import RequestProject.Parshin.Horikawa.Multiplication
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.OddCompensation
open ArithCoh.Parshin.Horikawa

/-- Basis-change formula with arbitrary reference determinant and real-valued
normalized order. It does not posit an inclusion between the two lattices. -/
theorem multiplication_lattice_order {K : Type*} [Field K]
    (order : Kˣ →* Multiplicative ℝ)
    (A : Matrix (Fin 3) (Fin 3) K) (B ν ν₀ : Matrix (Fin 6) (Fin 6) K)
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) (hν : ν.det ≠ 0) (h₀ : ν₀.det ≠ 0)
    (hdiagram : B*ν = ν₀*symmetricSquare A) :
    Multiplicative.toAdd (order (Units.mk0 ν.det hν)) =
      Multiplicative.toAdd (order (Units.mk0 ν₀.det h₀)) +
      4*Multiplicative.toAdd (order (Units.mk0 A.det hA)) -
      Multiplicative.toAdd (order (Units.mk0 B.det hB)) := by
  have hd := congrArg Matrix.det hdiagram
  rw [Matrix.det_mul, Matrix.det_mul, symmetric_square_det] at hd
  have hdu : Units.mk0 B.det hB * Units.mk0 ν.det hν =
      Units.mk0 ν₀.det h₀ * (Units.mk0 A.det hA)^4 := by
    apply Units.ext
    simpa only [Units.val_mul, Units.val_mk0, Units.val_pow_eq_pow_val] using hd
  have ho := congrArg (fun x => Multiplicative.toAdd (order x)) hdu
  simp only [map_mul, map_pow, toAdd_mul, toAdd_pow, nsmul_eq_mul] at ho
  norm_num at ho
  linarith

/-- The actual forward basis-change matrix yields the required diagram. -/
theorem inverse_basis_diagram {K : Type*} [Field K]
    (A : Matrix (Fin 3) (Fin 3) K) (B ν₀ : Matrix (Fin 6) (Fin 6) K)
    (hB : B.det ≠ 0) :
    B * (B⁻¹ * ν₀ * symmetricSquare A) = ν₀ * symmetricSquare A := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv B]
  · simp
  · exact isUnit_iff_ne_zero.mpr hB

def gamma (index₁ index₂ separating : ℝ) : ℝ := 4*index₁-index₂-2*separating

/-- Weighted-chart cancellation. The stable indices remain explicit inputs. -/
theorem weighted_dyadic_cancellation (k index₁ index₂ separating : ℝ) :
    (k+gamma index₁ index₂ separating)*Real.log 2 - (1+k)*Real.log 2 =
      (gamma index₁ index₂ separating-1)*Real.log 2 := by ring

/-- Infinity-chart cancellation when the reference multiplication is a unit. -/
theorem infinity_dyadic_cancellation (index₁ index₂ separating : ℝ) :
    gamma index₁ index₂ separating*Real.log 2 - Real.log 2/2 =
      (gamma index₁ index₂ separating-1/2)*Real.log 2 := by ring

end ArithCoh.Parshin.OddCompensation
