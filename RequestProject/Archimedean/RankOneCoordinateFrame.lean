module

public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.RingTheory.TensorProduct.Free

/-! Elementary coefficient normalization for a one-element module basis.
A functional normalized at a vector detects a nonzero coefficient at its
point, and making that coefficient a unit turns the vector into a basis. -/

@[expose] public noncomputable section

open scoped TensorProduct

namespace ArithCoh.Archimedean

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The literal coefficient identity in a one-element basis. -/
theorem rankOne_coordinate_smul (b : Module.Basis (Fin 1) R M) (v : M) :
    b.repr v 0 • b 0 = v := by
  simpa only [Fintype.sum_unique] using b.sum_repr v

/-- A functional taking the vector to one forces its coefficient to have
nonzero evaluation in the target field. -/
theorem rankOne_coordinate_eval_ne_zero {F : Type*} [Field F] [Algebra R F]
    (b : Module.Basis (Fin 1) R M) (l : M →ₗ[R] F)
    (v : M) (hv : l v = 1) : algebraMap R F (b.repr v 0) ≠ 0 := by
  intro hzero
  have hvzero : l v = 0 := by
    rw [← rankOne_coordinate_smul b v, map_smul, Algebra.smul_def, hzero, zero_mul]
  exact one_ne_zero (hv.symm.trans hvzero)

/-- Rescale the original basis by the now-invertible actual coefficient. -/
def rankOneCoordinateBasis (b : Module.Basis (Fin 1) R M) (v : M)
    (h : IsUnit (b.repr v 0)) : Module.Basis (Fin 1) R M :=
  b.isUnitSMul (w := fun _ => b.repr v 0) (fun _ => h)

theorem rankOneCoordinateBasis_apply (b : Module.Basis (Fin 1) R M)
    (v : M) (h : IsUnit (b.repr v 0)) : rankOneCoordinateBasis b v h 0 = v := by
  rw [rankOneCoordinateBasis, Module.Basis.isUnitSMul_apply]
  exact rankOne_coordinate_smul b v

/-- After scalar extension in which the actual coefficient is a unit, the
original vector itself is a basis vector of the actual tensor module. -/
theorem exists_rankOneCoordinateBasis_baseChange
    {A : Type*} [CommRing A] [Algebra R A]
    (b : Module.Basis (Fin 1) R M) (v : M)
    (h : IsUnit (algebraMap R A (b.repr v 0))) :
    ∃ e : Module.Basis (Fin 1) A (A ⊗[R] M), e 0 = 1 ⊗ₜ[R] v := by
  let bA := Algebra.TensorProduct.basis A b
  have hcoeff : bA.repr (1 ⊗ₜ[R] v) 0 = algebraMap R A (b.repr v 0) := by
    change (Algebra.TensorProduct.basis A b).repr (1 ⊗ₜ[R] v) 0 = _
    rw [Algebra.TensorProduct.basis_repr_tmul, one_smul, Finsupp.mapRange_apply]
  have hunit : IsUnit (bA.repr (1 ⊗ₜ[R] v) 0) := hcoeff.symm ▸ h
  exact ⟨rankOneCoordinateBasis bA (1 ⊗ₜ[R] v) hunit,
    rankOneCoordinateBasis_apply bA (1 ⊗ₜ[R] v) hunit⟩

end ArithCoh.Archimedean
