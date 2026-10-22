module

public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Ordinary reversed dual and its determinant class

For `P` in cohomological degrees `0,1`, this reversed two-term complex is
`RHom(P,R)[-1]` under `(C[1])^i = C^(i+1)`. Its differential is the negative transpose,
the same elementwise convention as the accepted `Arith.ReversedDual.revD`.
There is no codifferent coefficient here.
-/

@[expose] public section

namespace ArithCoh.DRR

variable {R : Type*} [CommRing R]
  {P0 P1 : Type*} [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]

/-- Ordinary `R`-linear reversed dual differential, in degrees `0,1`. -/
def dualD (d : P0 →ₗ[R] P1) : Module.Dual R P1 →ₗ[R] Module.Dual R P0 :=
  -(LinearMap.lcomp R R d)

@[simp] theorem dualD_apply (d : P0 →ₗ[R] P1) (φ : Module.Dual R P1) :
    dualD d φ = -(φ ∘ₗ d) := rfl

/-- Direct evaluation records the minus sign independently of any Picard-class calculation. -/
@[simp] theorem dualD_apply_apply (d : P0 →ₗ[R] P1) (φ : Module.Dual R P1) (p : P0) :
    dualD d φ p = -(φ (d p)) := rfl

@[simp] theorem dualD_zero : dualD (0 : P0 →ₗ[R] P1) = 0 := by
  ext φ p
  simp


end ArithCoh.DRR

