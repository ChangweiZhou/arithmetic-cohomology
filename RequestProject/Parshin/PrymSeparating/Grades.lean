import RequestProject.Parshin.PrymSeparating.RootStrata
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PrymSeparating

/-- Three actual coordinate spaces, with integral norm weights 0,1,2 in
r=sqrt L. This construction makes sense for arbitrary grade dimensions. -/
abbrev GradedCoordinates (n₀ n₁ n₂ : ℕ) :=
  (Fin n₀ → ℚ) × ((Fin n₁ → ℚ) × (Fin n₂ → ℚ))

theorem graded_coordinates_rank (n₀ n₁ n₂ : ℕ) :
    Module.finrank ℚ (GradedCoordinates n₀ n₁ n₂)=n₀+n₁+n₂ := by
  simp [GradedCoordinates,Module.finrank_prod,Nat.add_assoc]

def gradeWeights (n₀ n₁ n₂ : ℕ) (r : ℂ) :
    Fin n₀ ⊕ (Fin n₁ ⊕ Fin n₂) → ℂ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => r) (fun _ => r^2))

def gradeScale (n₀ n₁ n₂ : ℕ) (r : ℂ) := Matrix.diagonal (gradeWeights n₀ n₁ n₂ r)

theorem grade_scale_det (n₀ n₁ n₂ : ℕ) (r : ℂ) :
    (gradeScale n₀ n₁ n₂ r).det=r^(n₁+2*n₂) := by
  simp [gradeScale,gradeWeights,Matrix.det_diagonal,Fintype.prod_sum_type,pow_mul,pow_add]

theorem source_scale_det (b t : ℕ) (r : ℂ) :
    (gradeScale (3*b+t) t t r).det=r^(3*t) := by
  rw [grade_scale_det]
  congr 1; omega

theorem separating_source_grades :
    (3*18+45,45,45)=(99,45,45) := by norm_num

theorem separating_source_rank : Module.finrank ℚ (GradedCoordinates 99 45 45)=189 := by
  rw [graded_coordinates_rank]

theorem separating_source_scale_det (r : ℂ) :
    (gradeScale 99 45 45 r).det=r^135 := by
  rw [grade_scale_det]

theorem separating_target_scale_det (r : ℂ) :
    (gradeScale 4 1 1 r).det=r^3 := by rw [grade_scale_det]

/-- Rank subtraction for the kernel of an actual surjective grade map.
No kernel dimension is supplied as an assumption. -/
theorem coordinate_kernel_rank {𝕜 : Type*} [DivisionRing 𝕜] {p q : ℕ}
    (f : (Fin p → 𝕜) →ₗ[𝕜] (Fin q → 𝕜)) (hf : Function.Surjective f) :
    Module.finrank 𝕜 (LinearMap.ker f)=p-q := by
  have h := (LinearMap.ker f).finrank_quotient_add_finrank
  rw [(f.quotKerEquivOfSurjective hf).finrank_eq] at h
  simp only [Module.finrank_pi,Fintype.card_fin] at h
  omega

theorem grade_kernel_rank {p q : ℕ}
    (f : (Fin p → ℚ) →ₗ[ℚ] (Fin q → ℚ)) (hf : Function.Surjective f) :
    Module.finrank ℚ (LinearMap.ker f)=p-q := coordinate_kernel_rank f hf

theorem separating_graded_kernel_ranks
    (f₀ : (Fin 99 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ))
    (f₁ f₂ : (Fin 45 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ))
    (h₀ : Function.Surjective f₀) (h₁ : Function.Surjective f₁)
    (h₂ : Function.Surjective f₂) :
    Module.finrank ℚ (LinearMap.ker f₀)=95 ∧
    Module.finrank ℚ (LinearMap.ker f₁)=44 ∧
    Module.finrank ℚ (LinearMap.ker f₂)=44 := by
  exact ⟨grade_kernel_rank f₀ h₀,grade_kernel_rank f₁ h₁,grade_kernel_rank f₂ h₂⟩

theorem separating_kernel_rank : Module.finrank ℚ (GradedCoordinates 95 44 44)=183 := by
  rw [graded_coordinates_rank]

theorem separating_kernel_scale_det (r : ℂ) :
    (gradeScale 95 44 44 r).det=r^132 := by rw [grade_scale_det]

end ArithCoh.Parshin.PrymSeparating
