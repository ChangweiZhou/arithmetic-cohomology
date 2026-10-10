module

public import RequestProject.Archimedean.WentworthGreenHilbertLaxMilgram
public import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

/-!
# Wentworth: a checked Woodbury/factor-swap inverse in Hilbert space

The preceding Green Lax-Milgram result proves that
  U = I + S† Q S
is a boundedly invertible endomorphism of any complete real Hilbert space,
under explicit Green positivity and frequency-form half bounds.

The actual *normalized harmonic* continuation instead uses
  A = I + S S† Q.
This file proves A is invertible from the independently constructed U
using a two-sided noncommutative Woodbury identity. No commuting of
S and Q, nor an operator-norm smallness assumption, is introduced.

In the literal Fourier model a separately checked self-adjoint
square-root multiplier will identify S†=S and SS†=diag(k_t).
This file proves the operator algebra, not that analytic identification.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthGreenWoodbury

open ArithCoh.Archimedean.WentworthGreenHilbert
open InnerProductSpace ContinuousLinearMap

/-- Ring-theoretic factor swap: from a two-sided inverse of 1+YX,
explicitly construct a two-sided inverse of 1+XY. No commutativity
is assumed. -/
theorem woodbury_ring_identity
    {R : Type*} [Ring R] (X Y Z : R)
    (hleft : (1 + Y * X) * Z = 1)
    (hright : Z * (1 + Y * X) = 1) :
    (1 + X * Y) * (1 - X * Z * Y) = 1 ∧
    (1 - X * Z * Y) * (1 + X * Y) = 1 := by
  constructor
  · calc
      (1 + X * Y) * (1 - X * Z * Y) =
          1 + X * (1 - (1 + Y * X) * Z) * Y := by noncomm_ring
      _ = 1 := by rw [hleft]; simp
  · calc
      (1 - X * Z * Y) * (1 + X * Y) =
          1 + X * (1 - Z * (1 + Y * X)) * Y := by noncomm_ring
      _ = 1 := by rw [hright]; simp

variable {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The nonsymmetric normalized harmonic preconditioner represented
by a square-root Fourier operator and its Hilbert adjoint. -/
def nonsymmetricPreconditioner (S Q : H →L[ℝ] H) : H →L[ℝ] H :=
  1 + S.comp (S.adjoint.comp Q)

/-- The candidate Woodbury inverse uses the GENUINE Lax-Milgram inverse. -/
def nonsymmetricInverse (N S Q : H →L[ℝ] H)
    (hGreen : ∀ y : H, 0 ≤ ⟪N y + Q y, y⟫_ℝ)
    (hFreq : ∀ x : H, ⟪N (S x), S x⟫_ℝ ≤ (1 / 2 : ℝ) * ‖x‖^2) :
    H →L[ℝ] H :=
  let E := greenHilbertEquiv N S Q hGreen hFreq
  1 - S.comp (E.symm.toContinuousLinearMap.comp (S.adjoint.comp Q))

/-- The Lax-Milgram equivalence agrees with the exact map
I+(S†Q)S, needed before applying the noncommutative identity. -/
theorem greenHilbertEquiv_operator_eq (N S Q : H →L[ℝ] H)
    (hGreen : ∀ y : H, 0 ≤ ⟪N y + Q y, y⟫_ℝ)
    (hFreq : ∀ x : H, ⟪N (S x), S x⟫_ℝ ≤ (1 / 2 : ℝ) * ‖x‖^2) :
    1 + (S.adjoint.comp Q).comp S =
      (greenHilbertEquiv N S Q hGreen hFreq).toContinuousLinearMap := by
  ext x
  change x + S.adjoint (Q (S x)) =
    greenHilbertEquiv N S Q hGreen hFreq x
  exact (greenHilbertEquiv_apply N S Q hGreen hFreq x).symm

/-- The two-sided inverse equations used by Woodbury are proved by the
existing continuous linear equivalence, not postulated. -/
theorem greenHilbertEquiv_operator_inverse (N S Q : H →L[ℝ] H)
    (hGreen : ∀ y : H, 0 ≤ ⟪N y + Q y, y⟫_ℝ)
    (hFreq : ∀ x : H, ⟪N (S x), S x⟫_ℝ ≤ (1 / 2 : ℝ) * ‖x‖^2) :
    let U : H →L[ℝ] H := 1 + (S.adjoint.comp Q).comp S
    let C : H →L[ℝ] H :=
      (greenHilbertEquiv N S Q hGreen hFreq).symm.toContinuousLinearMap
    U * C = 1 ∧ C * U = 1 := by
  dsimp only
  rw [greenHilbertEquiv_operator_eq N S Q hGreen hFreq]
  constructor
  · ext x
    change greenHilbertEquiv N S Q hGreen hFreq
      ((greenHilbertEquiv N S Q hGreen hFreq).symm x) = x
    exact (greenHilbertEquiv N S Q hGreen hFreq).apply_symm_apply x
  · ext x
    change (greenHilbertEquiv N S Q hGreen hFreq).symm
      (greenHilbertEquiv N S Q hGreen hFreq x) = x
    exact (greenHilbertEquiv N S Q hGreen hFreq).symm_apply_apply x

/-- Nonperturbative TWO-SIDED inverse of I+S S† Q, for an arbitrary
bounded Q with the Green and frequency quadratic-form inputs.
No finite dimensionality and no upper bound on norm Q is required. -/
theorem nonsymmetricInverse_two_sided (N S Q : H →L[ℝ] H)
    (hGreen : ∀ y : H, 0 ≤ ⟪N y + Q y, y⟫_ℝ)
    (hFreq : ∀ x : H, ⟪N (S x), S x⟫_ℝ ≤ (1 / 2 : ℝ) * ‖x‖^2) :
    (nonsymmetricPreconditioner S Q) *
      (nonsymmetricInverse N S Q hGreen hFreq) = 1 ∧
    (nonsymmetricInverse N S Q hGreen hFreq) *
      (nonsymmetricPreconditioner S Q) = 1 := by
  let X : H →L[ℝ] H := S
  let Y : H →L[ℝ] H := S.adjoint.comp Q
  let Z : H →L[ℝ] H :=
    (greenHilbertEquiv N S Q hGreen hFreq).symm.toContinuousLinearMap
  have hE := greenHilbertEquiv_operator_inverse N S Q hGreen hFreq
  have hL : (1 + Y * X) * Z = 1 := by
    simpa only [X, Y, Z, ContinuousLinearMap.mul_def] using hE.1
  have hR : Z * (1 + Y * X) = 1 := by
    simpa only [X, Y, Z, ContinuousLinearMap.mul_def] using hE.2
  have h := woodbury_ring_identity X Y Z hL hR
  simpa only [X, Y, Z, nonsymmetricPreconditioner, nonsymmetricInverse,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using h

/-- The derived inverse is everywhere defined, and is a genuine right
inverse of the target Fourier preconditioner. -/
theorem nonsymmetricInverse_right (N S Q : H →L[ℝ] H)
    (hGreen : ∀ y : H, 0 ≤ ⟪N y + Q y, y⟫_ℝ)
    (hFreq : ∀ x : H, ⟪N (S x), S x⟫_ℝ ≤ (1 / 2 : ℝ) * ‖x‖^2)
    (g : H) :
    nonsymmetricPreconditioner S Q
      (nonsymmetricInverse N S Q hGreen hFreq g) = g := by
  have h := (nonsymmetricInverse_two_sided N S Q hGreen hFreq).1
  have hg := congrArg (fun T : H →L[ℝ] H => T g) h
  simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.one_apply] using hg

/-- Also a genuine left inverse; this rules out an unproven surjectivity
or an arbitrary choice of preimage. -/
theorem nonsymmetricInverse_left (N S Q : H →L[ℝ] H)
    (hGreen : ∀ y : H, 0 ≤ ⟪N y + Q y, y⟫_ℝ)
    (hFreq : ∀ x : H, ⟪N (S x), S x⟫_ℝ ≤ (1 / 2 : ℝ) * ‖x‖^2)
    (f : H) :
    nonsymmetricInverse N S Q hGreen hFreq
      (nonsymmetricPreconditioner S Q f) = f := by
  have h := (nonsymmetricInverse_two_sided N S Q hGreen hFreq).2
  have hf := congrArg (fun T : H →L[ℝ] H => T f) h
  simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.one_apply] using hf

end ArithCoh.Archimedean.WentworthGreenWoodbury

end
