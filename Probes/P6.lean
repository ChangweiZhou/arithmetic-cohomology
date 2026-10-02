import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading

/-! P6: wedge product of exterior powers as a bilinear map, and the sum embedding. -/

open ExteriorAlgebra

variable (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]

-- wedge of homogeneous pieces, inside the exterior algebra
noncomputable def wedge (a b : ℕ) :
    ⋀[R]^a M →ₗ[R] ⋀[R]^b M →ₗ[R] ⋀[R]^(a + b) M :=
  LinearMap.mk₂ R
    (fun x y => ⟨(x : ExteriorAlgebra R M) * y, by
      rw [pow_add]; exact Submodule.mul_mem_mul x.2 y.2⟩)
    (by intros; ext; simp [add_mul])
    (by intros; ext; simp [smul_mul_assoc])
    (by intros; ext; simp [mul_add])
    (by intros; ext; simp [mul_smul_comm])

#check @exteriorPower.map
#check @exteriorPower.ιMulti

example (a b : ℕ) (x : ⋀[R]^a M) (y : ⋀[R]^b M) :
    ((wedge R M a b x y : ⋀[R]^(a + b) M) : ExteriorAlgebra R M) = (x : ExteriorAlgebra R M) * y := rfl
