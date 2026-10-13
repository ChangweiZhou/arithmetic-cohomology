module

public import RequestProject.Mumford.FiniteNormPositiveRatioNaturality
public import RequestProject.Mumford.FiniteNormGeometricMultiplication
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# G1.9 H11 — the ACTUAL normalized norm square forces a quadratic determinant-unit law

There is a precise distinction between two statements:

* the ACTUAL geometric finite-flat norm is natural under
  changes of original omega atlas (the H10 result);
* the SAME R_v-linear norm map, expressed using the FIXED original
  S6 global Q2/Q1/B determinant bases, is independent of atlas.

H11 showed that the remaining fixed-coordinate scalar is
  cP²/(cT*cB), where cP,cT,cB are exact nonzero transitions
between local bases in those SAME original K-generic spaces.

This module proves a genuine NON-TAUTOLOGICAL piece of the required
quadratic relation, extracted from the original geometric
normalized finite-norm square.

For any commutative R, three free rank-one R-modules X,Y,Z
and their primed counterparts, let

   s  : X tensor Z ~= Y tensor Y,
   s' : X' tensor Z' ~= Y' tensor Y'

be actual normalized norm squares with frames eX,eY,eZ and
eX',eY',eZ'. If ACTUAL equivalences u,v,w satisfy the square

   s ; (v tensor v) = (u tensor w) ; s',

then their precisely measured frame-change scalars

   cX = eX'(u(eX^-1(1))),
   cY = eY'(v(eY^-1(1))),
   cZ = eZ'(w(eZ^-1(1)))

obey the EXACT equality

                     cX * cZ = cY².

This is proved by evaluating the genuine commuting square on the
original tensor-product frame generator, expanding each transported
frame in the NEW frame, and applying the ACTUAL
TensorProduct.lid to the resulting target tensor. No Picard class,
desired comparison map, or scalar identity is a premise.

Instantiating with X=det(T_v), Y=det(P_v), Z=det(B_v)
and H10's genuine localized atlas square gives the GEOMETRIC
determinant-unit law. The remaining arithmetic step is to identify
these intrinsic frame-change scalars with the cT,cP,cB
of `OriginalS6HeightOneAtlasReferenceScalarBisection` via the
semilinear original S6 H0 generic maps and their fixed bases.

No Lean/Lake/CI/axiom audit; uncompiled source candidates.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Mumford.FiniteNormSquare

section FreeRankOneSquareTransition

variable {R X Y Z X' Y' Z' : Type*}
  [CommRing R]
  [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y]
  [AddCommGroup Z] [Module R Z]
  [AddCommGroup X'] [Module R X']
  [AddCommGroup Y'] [Module R Y']
  [AddCommGroup Z'] [Module R Z']

/-- Every vector in a TRUE free rank-one module expands in its
chosen native frame, with coefficient obtained by applying the
ACTUAL linear equivalence to R. -/
private theorem frame_expansion (e : X ≃ₗ[R] R) (x : X) :
    x = (e x) • (e.symm 1) := by
  apply e.injective
  simp only [map_smul, LinearEquiv.apply_symm_apply,
    smul_eq_mul, mul_one]

/-- The determinant-like transition between two GENUINE free
rank-one frames under a specified original linear equivalence.
This is a coefficient in R, not a unit chosen by assumption. -/
def frameTransitionScalar
    (e : X ≃ₗ[R] R) (e' : X' ≃ₗ[R] R)
    (u : X ≃ₗ[R] X') : R :=
  e' (u (e.symm 1))

/-- **Quadratic transition forced by the ACTUAL norm square.**

For the original Cartier finite-flat application take the
three rank-one modules to be determinant(T), determinant(P),
determinant(B). The finite-norm square itself forces
   cT*cB = cP²
in the genuine original local coefficient ring.

The statement's only compatibility premise is the
ALREADY CONSTRUCTED original multiplication/norm square;
there is NO assumption about transition coefficients. -/
theorem normalizedNormSquare_frameTransition
    (eX : X ≃ₗ[R] R) (eY : Y ≃ₗ[R] R)
    (eZ : Z ≃ₗ[R] R)
    (eX' : X' ≃ₗ[R] R) (eY' : Y' ≃ₗ[R] R)
    (eZ' : Z' ≃ₗ[R] R)
    (s : X ⊗[R] Z ≃ₗ[R] Y ⊗[R] Y)
    (s' : X' ⊗[R] Z' ≃ₗ[R] Y' ⊗[R] Y')
    (u : X ≃ₗ[R] X') (v : Y ≃ₗ[R] Y')
    (w : Z ≃ₗ[R] Z')
    (hSquare : s.trans (TensorProduct.congr v v) =
      (TensorProduct.congr u w).trans s')
    (hOld : s (eX.symm 1 ⊗ₜ[R] eZ.symm 1) =
      eY.symm 1 ⊗ₜ[R] eY.symm 1)
    (hNew : s' (eX'.symm 1 ⊗ₜ[R] eZ'.symm 1) =
      eY'.symm 1 ⊗ₜ[R] eY'.symm 1) :
    frameTransitionScalar eX eX' u *
      frameTransitionScalar eZ eZ' w =
        (frameTransitionScalar eY eY' v)^2 := by
  let cX := frameTransitionScalar eX eX' u
  let cY := frameTransitionScalar eY eY' v
  let cZ := frameTransitionScalar eZ eZ' w
  have hX : u (eX.symm 1) = cX • eX'.symm 1 :=
    frame_expansion eX' (u (eX.symm 1))
  have hY : v (eY.symm 1) = cY • eY'.symm 1 :=
    frame_expansion eY' (v (eY.symm 1))
  have hZ : w (eZ.symm 1) = cZ • eZ'.symm 1 :=
    frame_expansion eZ' (w (eZ.symm 1))
  have h := LinearEquiv.congr_fun hSquare
    (eX.symm 1 ⊗ₜ[R] eZ.symm 1)
  have hh :
      s' (u (eX.symm 1) ⊗ₜ[R] w (eZ.symm 1)) =
      v (eY.symm 1) ⊗ₜ[R] v (eY.symm 1) := by
    simpa only [LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      hOld] using h.symm
  rw [hX, hY, hZ] at hh
  have hTensor :
      (cX * cZ) • (eY'.symm 1 ⊗ₜ[R] eY'.symm 1) =
      (cY * cY) • (eY'.symm 1 ⊗ₜ[R] eY'.symm 1) := by
    simpa only [TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      smul_smul, map_smul, hNew] using hh
  let q : (Y' ⊗[R] Y') ≃ₗ[R] R :=
    (TensorProduct.congr eY' eY').trans
      (TensorProduct.lid R R)
  have hFrame :
      q (eY'.symm 1 ⊗ₜ[R] eY'.symm 1) = 1 := by
    simp [q, TensorProduct.congr_tmul]
  have hScalar := congrArg q hTensor
  simpa only [map_smul, hFrame, smul_eq_mul,
    mul_one, pow_two, cX, cY, cZ] using hScalar

end FreeRankOneSquareTransition

end ArithCoh.Mumford.FiniteNormSquare
