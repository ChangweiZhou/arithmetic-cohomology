module

public import RequestProject.Mumford.OriginalS6CanonicalTensorFraction
public import RequestProject.Mumford.OriginalS6PrincipalTensorEvaluation

/-!
# Identify the incoming canonical tensor evaluation with the checked norm coordinates

This compares the two actual maps on their literal common carriers, including
the contravariant dual in an equality-of-ideal transport. It supplies the
canonical evaluation's injectivity and the actual principal norm's scalar
formula. The original geometric ideal equalities and conjugacy still need
their own validation before specializing to an arithmetic curve.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

open ArithCoh.Mumford.FiniteNormSquare

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- The incoming bilinear evaluation and checked principal coordinate map
agree on the same tensor-dual module, not only on selected generators. -/
theorem originalTensorDualFraction_principal_eq
    (d e : K) (hd : d ≠ 0) (he : e ≠ 0) :
    originalTensorDualFraction (principalDetLine (R := R) d)
      (principalDetLine (R := R) e) (principalDetFrame (R := R) e he 1) =
      principalTensorEvaluation (R := R) d e hd he := by
  apply TensorProduct.ext'
  intro x f
  simpa only [originalTensorDualFraction_tmul] using
    (principalTensorEvaluation_tmul (R := R) d e hd he x f).symm

/-- Consequently the canonical evaluation is injective on the actual
principal source or target line. -/
theorem originalTensorDualFraction_principal_injective
    (d e : K) (hd : d ≠ 0) (he : e ≠ 0) :
    Function.Injective (originalTensorDualFraction
      (principalDetLine (R := R) d) (principalDetLine (R := R) e)
      (principalDetFrame (R := R) e he 1)) := by
  rw [originalTensorDualFraction_principal_eq d e hd he]
  exact principalTensorEvaluation_injective d e hd he

/-- Literal equality transports of ideals preserve the entire canonical
evaluation. The dual is transported by the inverse map, as in the original
Q2/Q1 and P/B coordinate constructions. -/
theorem originalTensorDualFraction_ofEq
    (I I' J J' : Submodule R K) (hI : I = I') (hJ : J = J') (d : J) :
    (originalTensorDualFraction I' J' ((LinearEquiv.ofEq J J' hJ) d)).comp
      (TensorProduct.congr (LinearEquiv.ofEq I I' hI)
        (LinearEquiv.ofEq J J' hJ).symm.dualMap).toLinearMap =
      originalTensorDualFraction I J d := by
  subst I'
  subst J'
  apply TensorProduct.ext'
  intro x f
  rfl

/-- The existing principal positive norm has the forced scalar in the
incoming canonical evaluation, for every integral tensor-dual input. -/
theorem originalTensorDualFraction_principalPositiveNorm
    (dT dP dB : K) (hT : dT ≠ 0) (hP : dP ≠ 0) (hB : dB ≠ 0)
    (z : principalDetLine (R := R) dT ⊗[R]
      Module.Dual R (principalDetLine (R := R) dP)) :
    originalTensorDualFraction (principalDetLine (R := R) dP)
      (principalDetLine (R := R) dB) (principalDetFrame (R := R) dB hB 1)
      (principalPositiveNormMap (R := R) dT dP dB hT hP hB z) =
      (dP ^ 2 / (dT * dB)) *
        originalTensorDualFraction (principalDetLine (R := R) dT)
          (principalDetLine (R := R) dP)
          (principalDetFrame (R := R) dP hP 1) z := by
  rw [originalTensorDualFraction_principal_eq dP dB hP hB,
    originalTensorDualFraction_principal_eq dT dP hT hP]
  exact principalPositiveNormMap_evaluation dT dP dB hT hP hB z

end ArithCoh.Mumford.OriginalS6Divisor
