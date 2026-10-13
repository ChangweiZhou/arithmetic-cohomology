module

public import RequestProject.SerreLambda.IntegralDeterminantAlgebraCore
public import RequestProject.SerreLambda.SquareZeroFieldDeterminantCore
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# DRR R31 — field determinant of an actual square-zero endomorphism

The original R30 integral total-Cartier quotient correction
S : H0_S6(Q_EF) →ₗ[O_K] H0_S6(Q_EF)
satisfies S ∘ S = 0.

This file proves the general FINITE-DIMENSIONAL FIELD lemma:
    det(id + s) = 1  whenever s ∘ s = 0.

Crucially the proof does NOT require an algebraically closed field,
choose Jordan normal form, use trace zero as a false substitute, or
assume a basis adapted to im(s) is integral.

Let I = range(s), let
    incl : I →ₗ[K] V,
    core : V →ₗ[K] I, core(v)=s(v).
Then incl ∘ core = s, while core ∘ incl = 0 by s²=0.
With actual K-bases of V and I the pinned Mathlib
`Matrix.det_one_add_mul_comm` (Sylvester / Weinstein–Aronszajn)
immediately gives

    det(1+incl*core) = det(1+core*incl) = det(1) = 1.

Unlike a proof that picks bases of all raw Cech modules, this lemma
is safely applied ONLY after passing to the finite-dimensional
fraction-field generic fibre of the already known finite-projective
O_K total quotient H0.

R31's remaining bridge is to transport this field determinant-one
identity through the ACTUAL `IntegralDeterminantData.basis`
and `determinantScalar` coordinates, then to the full
O_K determinant lattice. Source only; NO Lean build or axiom audit.
-/

/- The original field theorem is re-exported from its narrow checked core. -/
