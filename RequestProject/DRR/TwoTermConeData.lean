module

public import Mathlib.Algebra.Exact
public import RequestProject.DRR.LambdaClass

/-! Original algebraic Cone section of LambdaClass, with no class-level continuation. -/
@[expose] public section

namespace ArithCoh.DRR

section Cone

variable {R : Type*} [CommRing R]
  {P0 P1 Q0 Q1 : Type*} [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]

variable {d : P0 →ₗ[R] P1} {d' : Q0 →ₗ[R] Q1} {f0 : P0 →ₗ[R] Q0} {f1 : P1 →ₗ[R] Q1}

end Cone

end ArithCoh.DRR
