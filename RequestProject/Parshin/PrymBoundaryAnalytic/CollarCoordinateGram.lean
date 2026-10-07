import RequestProject.Parshin.PrymBoundaryAnalytic.CollarLogRadius
import Mathlib.LinearAlgebra.Matrix.PosDef

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
open scoped BigOperators ComplexOrder
open MeasureTheory

namespace ArithCoh.Parshin.PrymBoundaryAnalytic

/-- Standard coordinate Gram: the second basis vector occurs in the linear
argument of the actual collar integral, so coefficient columns use `v* G v`. -/
def collarCoordinateGram {m N : ℕ} (c : Fin m → ℂ)
    (f g : Fin m → Fin N → ℂ) (s : ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j => collarGram (c j) (c i) (f j) (g j) (f i) (g i) s

/-- Energy of the actual linear combination of the finite Laurent basis functions. -/
def collarCoordinateEnergy {m N : ℕ} (c : Fin m → ℂ)
    (f g : Fin m → Fin N → ℂ) (s : ℝ) (v : Fin m → ℂ) : ℝ :=
  ∫ x in (-s)..(0 : ℝ), ∫ θ in (0 : ℝ)..(2 * Real.pi),
    Complex.normSq (∑ j : Fin m, v j * collarPolynomial (c j) (f j) (g j) s x θ)

@[fun_prop] theorem collarPolynomial_continuous_joint {N : ℕ} (c : ℂ) (f g : Fin N → ℂ) (s : ℝ) :
    Continuous (fun p : ℝ × ℝ => collarPolynomial c f g s p.1 p.2) := by
  unfold collarPolynomial
  apply continuous_finset_sum
  intro i hi
  cases i with
  | none => simp only [collarCoefficient, collarFrequency, angularMode]; fun_prop
  | some i =>
    cases i <;> simp only [collarCoefficient, collarFrequency, angularMode] <;> fun_prop

theorem collar_coordinate_pointwise {m : ℕ} (v b : Fin m → ℂ) :
    (Complex.normSq (∑ j : Fin m, v j * b j) : ℂ) =
      ∑ i : Fin m, ∑ j : Fin m, star (v i) * (b j * star (b i)) * v j := by
  rw [← Complex.mul_conj]
  change (∑ j : Fin m, v j * b j) * star (∑ j : Fin m, v j * b j) = _
  simp only [star_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simp only [star_mul]
  ring

/-- The matrix identity follows from integration of the actual linear
combination; the integral is not defined to be the quadratic form. -/
theorem collarCoordinateEnergy_eq_quadratic {m N : ℕ} (c : Fin m → ℂ)
    (f g : Fin m → Fin N → ℂ) (s : ℝ) (v : Fin m → ℂ) :
    (collarCoordinateEnergy c f g s v : ℂ) =
      dotProduct (star v) ((collarCoordinateGram c f g s).mulVec v) := by
  unfold collarCoordinateEnergy
  rw [← intervalIntegral.integral_ofReal]
  have hp (x : ℝ) :
      (((∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.normSq
        (∑ j : Fin m, v j * collarPolynomial (c j) (f j) (g j) s x θ)) : ℝ) : ℂ) =
      ∑ i : Fin m, ∑ j : Fin m, star (v i) *
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          collarPolynomial (c j) (f j) (g j) s x θ *
            star (collarPolynomial (c i) (f i) (g i) s x θ)) * v j := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [collar_coordinate_pointwise]
    rw [intervalIntegral.integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [intervalIntegral.integral_finset_sum]
      · apply Finset.sum_congr rfl
        intro j hj
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
      · intro j hj
        apply Continuous.intervalIntegrable
        have hjc := (collarPolynomial_continuous_joint (c j) (f j) (g j) s).comp
          (continuous_const.prodMk continuous_id : Continuous (fun θ : ℝ => (x, θ)))
        have hic := (collarPolynomial_continuous_joint (c i) (f i) (g i) s).comp
          (continuous_const.prodMk continuous_id : Continuous (fun θ : ℝ => (x, θ)))
        fun_prop
    · intro i hi
      apply Continuous.intervalIntegrable
      have hc (j : Fin m) := (collarPolynomial_continuous_joint (c j) (f j) (g j) s).comp
        (continuous_const.prodMk continuous_id : Continuous (fun θ : ℝ => (x, θ)))
      fun_prop
  conv_lhs =>
    enter [1, x]
    rw [hp]
  rw [intervalIntegral.integral_finset_sum]
  · simp only [dotProduct, Matrix.mulVec, collarCoordinateGram, Pi.star_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [intervalIntegral.integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
      simp only [collarGram, mul_assoc]
    · intro j hj
      apply Continuous.intervalIntegrable
      simp_rw [collar_angular_gram]
      fun_prop
  · intro i hi
    apply Continuous.intervalIntegrable
    simp_rw [collar_angular_gram]
    fun_prop

theorem collarCoordinateEnergy_nonneg {m N : ℕ} (c : Fin m → ℂ)
    (f g : Fin m → Fin N → ℂ) (s : ℝ) (hs : 0 ≤ s) (v : Fin m → ℂ) :
    0 ≤ collarCoordinateEnergy c f g s v := by
  unfold collarCoordinateEnergy
  apply intervalIntegral.integral_nonneg_of_forall (by linarith)
  intro x
  exact intervalIntegral.integral_nonneg_of_forall (by positivity)
    (fun _ => Complex.normSq_nonneg _)

theorem collarCoordinateGram_isHermitian {m N : ℕ} (c : Fin m → ℂ)
    (f g : Fin m → Fin N → ℂ) (s : ℝ) :
    (collarCoordinateGram c f g s).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [collarCoordinateGram, collarGram_exact, Complex.star_def,
    map_mul, map_add, map_sum, Complex.conj_ofReal, map_ofNat,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  simp only [mul_comm, mul_left_comm, mul_assoc]

/-- The standard coordinate Gram of actual collar functions is positive
semidefinite on any cylinder of nonnegative length. -/
theorem collarCoordinateGram_posSemidef {m N : ℕ} (c : Fin m → ℂ)
    (f g : Fin m → Fin N → ℂ) (s : ℝ) (hs : 0 ≤ s) :
    (collarCoordinateGram c f g s).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨collarCoordinateGram_isHermitian c f g s, ?_⟩
  intro v
  rw [← collarCoordinateEnergy_eq_quadratic]
  exact RCLike.nonneg_iff.mpr
    ⟨by simpa using collarCoordinateEnergy_nonneg c f g s hs v, by simp⟩

end ArithCoh.Parshin.PrymBoundaryAnalytic
