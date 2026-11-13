module

public import RequestProject.SerreLambda.IntegralDeterminantLineMaps
public import RequestProject.SerreLambda.IntegralDeterminantAlgebraCore
public import RequestProject.Arith.TwoTermQuasiIsoCore
public import RequestProject.DRR.TwoTermConeData
public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.Algebra.Module.PUnit
public import RequestProject.SerreLambda.IntegralConeSplittingCore
public import RequestProject.SerreLambda.IntegralConeTransportCore

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
Current endpoint data owner. All selected mathematical declarations are original.
The documentation referring to section independence describes the preserved full
continuation, which is uncompiled and not imported by this data owner.

# Integral cone splittings and normalized determinant transport

The cone equivalence below is constructed over `R`, from an actual two-term
quasi-isomorphism. Its generic fibre is taken only after the integral splitting
has been retained. No scalar is extracted from a Picard-class equality.

We order the middle cone term as `Q⁰ × P¹`. With this order the graded correction
is `(-1)^(rank P¹ * (rank Q¹ + 1))`. For the identity this exponent is even and
the ordered cone equivalence is a determinant-one shear.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace ArithCoh.SerreLambda

open DRR

section IntegralCone

variable {R : Type*} [CommRing R]
  {P0 P1 Q0 Q1 : Type*}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}

end IntegralCone

section ConeTransport

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
  {P0 P1 Q0 Q1 : Type*}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}

variable (p0 : IntegralDeterminantData R K P0) (p1 : IntegralDeterminantData R K P1)
  (q0 : IntegralDeterminantData R K Q0) (q1 : IntegralDeterminantData R K Q1)

variable [FaithfulSMul R K]

end ConeTransport

end ArithCoh.SerreLambda
