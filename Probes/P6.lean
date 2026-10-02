import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading

/-! P6 (revised): wedge product of exterior powers as a bilinear map. -/

open ExteriorAlgebra

variable (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]

theorem wedge_mem {a b : ℕ} {x y : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^a M) (hy : y ∈ ⋀[R]^b M) :
    x * y ∈ ⋀[R]^(a + b) M := by
  unfold exteriorPower at *
  rw [pow_add]
  exact Submodule.mul_mem_mul hx hy

noncomputable def wedge (a b : ℕ) :
    ⋀[R]^a M →ₗ[R] ⋀[R]^b M →ₗ[R] ⋀[R]^(a + b) M :=
  LinearMap.mk₂ R
    (fun x y => ⟨(x : ExteriorAlgebra R M) * y, wedge_mem R M x.2 y.2⟩)
    (by intros; ext; simp [add_mul])
    (by intros; ext; simp)
    (by intros; ext; simp [mul_add])
    (by intros; ext; simp)

theorem wedge_coe (a b : ℕ) (x : ⋀[R]^a M) (y : ⋀[R]^b M) :
    ((wedge R M a b x y : ⋀[R]^(a + b) M) : ExteriorAlgebra R M) = (x : ExteriorAlgebra R M) * y := rfl
