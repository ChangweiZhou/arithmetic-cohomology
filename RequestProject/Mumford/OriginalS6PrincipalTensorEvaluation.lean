module

public import RequestProject.Mumford.FiniteNormPrincipalCoordinatesCore
public import RequestProject.Mumford.OriginalS6CanonicalDualFraction
public import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Canonical generic evaluation of the original principal positive norm

The map is evaluated on the literal principal tensor-dual modules. Its value
on a pure tensor is x * f(d)/d, and its injectivity is proved from the native
principal-span equivalences and the injective fraction-field map. The exact
existing principalPositiveNormMap then acts by deltaP^2/(deltaT*deltaB) on
all elements. No norm-map equality or scalar-action premise is supplied.

This source candidate still needs its focused check. Specializing it through
the original geometric conjugacy and ideal equalities remains a later step.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Mumford.FiniteNormSquare

open ArithCoh.Mumford.OriginalS6Divisor

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- Evaluate the unit tensor-dual coordinates in the coefficient ring. -/
noncomputable def principalRatioCoordinates
    (d e : K) (hd : d ≠ 0) (he : e ≠ 0) :
    (principalDetLine (R := R) d ⊗[R]
      Module.Dual R (principalDetLine (R := R) e)) ≃ₗ[R] R :=
  (principalPositiveSourceCoordinates (R := R) d e hd he).trans
    ((TensorProduct.lid R (Module.Dual R R)).trans
      (LinearMap.ringLmapEquivSelf R R R))

/-- The generic evaluation retains the actual two principal generators. -/
noncomputable def principalTensorEvaluation
    (d e : K) (hd : d ≠ 0) (he : e ≠ 0) :
    (principalDetLine (R := R) d ⊗[R]
      Module.Dual R (principalDetLine (R := R) e)) →ₗ[R] K :=
  (d / e) • ((Algebra.linearMap R K).comp
    (principalRatioCoordinates (R := R) d e hd he).toLinearMap)

theorem principalTensorEvaluation_apply
    (d e : K) (hd : d ≠ 0) (he : e ≠ 0)
    (z : principalDetLine (R := R) d ⊗[R]
      Module.Dual R (principalDetLine (R := R) e)) :
    principalTensorEvaluation (R := R) d e hd he z =
      (d / e) * algebraMap R K
        (principalRatioCoordinates (R := R) d e hd he z) := rfl

/-- This is the genuine fraction of a dual functional, not a chosen output
coordinate on a different line. -/
theorem principalTensorEvaluation_tmul
    (d e : K) (hd : d ≠ 0) (he : e ≠ 0)
    (x : principalDetLine (R := R) d)
    (f : Module.Dual R (principalDetLine (R := R) e)) :
    principalTensorEvaluation (R := R) d e hd he (x ⊗ₜ[R] f) =
      (x : K) * originalDualFraction (principalDetLine (R := R) e)
        (principalDetFrame (R := R) e he 1) f := by
  have hc : principalRatioCoordinates (R := R) d e hd he (x ⊗ₜ[R] f) =
      (principalDetFrame (R := R) d hd).symm x *
        f (principalDetFrame (R := R) e he 1) := by
    simp [principalRatioCoordinates, principalPositiveSourceCoordinates,
      LinearMap.ringLmapEquivSelf, smul_eq_mul]
  have hx : algebraMap R K ((principalDetFrame (R := R) d hd).symm x) * d =
      (x : K) := by
    simpa only [principalDetFrame, Algebra.smul_def] using
      (LinearEquiv.toSpanNonzeroSingleton_symm_apply_smul R K d hd x)
  have he1 : ((principalDetFrame (R := R) e he 1 :
      principalDetLine (R := R) e) : K) = e := by
    simp [principalDetFrame]
  rw [principalTensorEvaluation_apply, hc, map_mul]
  unfold originalDualFraction
  rw [he1, ← hx]
  ring

/-- Evaluation loses no integral tensor-dual data. -/
theorem principalTensorEvaluation_injective
    (d e : K) (hd : d ≠ 0) (he : e ≠ 0) :
    Function.Injective (principalTensorEvaluation (R := R) d e hd he) := by
  intro x y h
  apply (principalRatioCoordinates (R := R) d e hd he).injective
  apply IsFractionRing.injective R K
  exact mul_left_cancel₀ (div_ne_zero hd he) h

/-- The scalar of the existing entire principal positive norm is forced by
its literal source and target generators, on every input. -/
theorem principalPositiveNormMap_evaluation
    (dT dP dB : K) (hT : dT ≠ 0) (hP : dP ≠ 0) (hB : dB ≠ 0)
    (z : principalDetLine (R := R) dT ⊗[R]
      Module.Dual R (principalDetLine (R := R) dP)) :
    principalTensorEvaluation (R := R) dP dB hP hB
      (principalPositiveNormMap (R := R) dT dP dB hT hP hB z) =
      (dP ^ 2 / (dT * dB)) *
        principalTensorEvaluation (R := R) dT dP hT hP z := by
  have hc : principalRatioCoordinates (R := R) dP dB hP hB
      (principalPositiveNormMap (R := R) dT dP dB hT hP hB z) =
      principalRatioCoordinates (R := R) dT dP hT hP z := by
    simp only [principalRatioCoordinates, principalPositiveNormMap,
      principalPositiveTargetCoordinates, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
  rw [principalTensorEvaluation_apply, hc, principalTensorEvaluation_apply]
  field_simp [hT, hP, hB] <;> ring

end ArithCoh.Mumford.FiniteNormSquare
