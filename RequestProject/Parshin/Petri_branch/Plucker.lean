import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.Petri_branch
variable {R : Type*} [CommRing R] {r m : ℕ}

def rowMinor (E : Matrix (Fin m) (Fin r) R) (j : Fin r→Fin m) : R :=
  (E.submatrix j id).det

def rowMinorIdeal (E : Matrix (Fin m) (Fin r) R) : Ideal R :=
  Ideal.span (Set.range (rowMinor E))

/-- Every maximal row selection is retained, including mixed selections. -/
theorem row_minor_mul (E : Matrix (Fin m) (Fin r) R) (M : Matrix (Fin r) (Fin r) R)
    (j : Fin r→Fin m) : rowMinor (E*M) j=rowMinor E j*M.det := by
  have h : (E*M).submatrix j id=E.submatrix j id*M := by
    ext i k
    simp [Matrix.mul_apply]
  unfold rowMinor
  rw [h,Matrix.det_mul]

/-- Full integral Plucker content factorization over any commutative ring. -/
theorem row_minor_ideal_mul (E : Matrix (Fin m) (Fin r) R) (M : Matrix (Fin r) (Fin r) R) :
    rowMinorIdeal (E*M)=Ideal.span {M.det}*rowMinorIdeal E := by
  unfold rowMinorIdeal
  rw [Ideal.span_mul_span]
  congr 1
  ext x
  simp only [Set.mem_range,Set.mem_mul,Set.mem_singleton_iff]
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨M.det,rfl,rowMinor E j,⟨j,rfl⟩,by rw [row_minor_mul,mul_comm]⟩
  · rintro ⟨a,rfl,b,⟨j,rfl⟩,rfl⟩
    exact ⟨j,by rw [row_minor_mul,mul_comm]⟩

/-- A unit minor proves primitivity of the entire packet. -/
theorem row_minor_ideal_top (E : Matrix (Fin m) (Fin r) R) (j : Fin r→Fin m)
    (hu : IsUnit (rowMinor E j)) : rowMinorIdeal E=⊤ := by
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self j)) hu

def fullMinorMass (E : Matrix (Fin m) (Fin r) ℂ) : ℝ :=
  ∑ j : Fin r→Fin m, ‖rowMinor E j‖^2

theorem fullMinorMass_nonneg (E : Matrix (Fin m) (Fin r) ℂ) : 0≤fullMinorMass E :=
  Finset.sum_nonneg (fun _ _=>sq_nonneg _)

theorem full_minor_mass_mul (E : Matrix (Fin m) (Fin r) ℂ)
    (M : Matrix (Fin r) (Fin r) ℂ) :
    fullMinorMass (E*M)=‖M.det‖^2*fullMinorMass E := by
  unfold fullMinorMass
  simp_rw [row_minor_mul,norm_mul,mul_pow]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

def fullPluckerNorm (E : Matrix (Fin m) (Fin r) ℂ) : ℝ := Real.sqrt (fullMinorMass E)

/-- The same complete vector satisfies the exact complex norm comparison.
This does not bound a quotient by separate upper bounds. -/
theorem full_plucker_norm_mul (E : Matrix (Fin m) (Fin r) ℂ)
    (M : Matrix (Fin r) (Fin r) ℂ) :
    fullPluckerNorm (E*M)=‖M.det‖*fullPluckerNorm E := by
  unfold fullPluckerNorm
  rw [full_minor_mass_mul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _)]

end ArithCoh.Parshin.Petri_branch
