module
public import RequestProject.Parshin.AllPrime.Results
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.AllPrime
open ArithCoh.Parshin.K4Pencil

/-- The six nonzero quartic coefficient slots have common divisors exactly
when the two integral parameter coordinates do. -/
theorem coefficient_common_divisors (k u v : ℤ) :
    (k ∣ v ∧ k ∣ u ∧ k ∣ u ∧ k ∣ u ∧ k ∣ 2*v ∧ k ∣ 3*v) ↔ (k ∣ u ∧ k ∣ v) := by
  constructor
  · intro h
    exact ⟨h.2.1,h.1⟩
  · intro h
    exact ⟨h.2,h.1,h.1,h.1,dvd_mul_of_dvd_right h.2 2,dvd_mul_of_dvd_right h.2 3⟩

theorem determinant_frame_scaling {R : Type*} [CommRing R]
    (s : R) (A : Matrix (Fin 3) (Fin 3) R) : (s • A).det = s^3*A.det := by
  simp [Matrix.det_smul]

theorem gram_frame_scaling {R : Type*} [CommRing R]
    (t : R) (G : Matrix (Fin 3) (Fin 3) R) : ((t^2) • G).det = t^6*G.det := by
  rw [determinant_frame_scaling]
  ring

theorem D_complex_cast (t : ℝ) : D (t:ℂ) = ((D t:ℝ):ℂ) := by simp [D]

/-- This is the algebraic Jacobian test. The implication from this test to
scheme-theoretic smoothness remains the standard geometric criterion. -/
theorem no_projective_singular_point {n : ℂ} (hD : D n ≠ 0) :
    ∀ x y z : ℂ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) →
      ¬ (partialX n x y z = 0 ∧ partialY n x y z = 0 ∧ partialZ n x y z = 0) := by
  intro x y z hpoint hsing
  have hB : (B:ℂ) ≠ 0 := by norm_num [B,T₀,R₀]
  exact hD (homogeneous_singular_parameter hB hpoint hsing.1 hsing.2.1 hsing.2.2)

theorem compact_no_projective_singular_point {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∀ x y z : ℂ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) →
      ¬ (partialX (t:ℂ) x y z = 0 ∧ partialY (t:ℂ) x y z = 0 ∧ partialZ (t:ℂ) x y z = 0) := by
  apply no_projective_singular_point
  rw [D_complex_cast]
  exact Complex.ofReal_ne_zero.mpr (ne_of_lt (compact_D_negative h0 h1))

theorem tail_no_projective_singular_point {t : ℝ} (ht : 1024 ≤ t) :
    ∀ x y z : ℂ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) →
      ¬ (partialX (t:ℂ) x y z = 0 ∧ partialY (t:ℂ) x y z = 0 ∧ partialZ (t:ℂ) x y z = 0) := by
  apply no_projective_singular_point
  rw [D_complex_cast]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (D_positive ht))
end ArithCoh.Parshin.AllPrime
