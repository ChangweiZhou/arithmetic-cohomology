module

public import RequestProject.Mumford.OriginalS6CanonicalTensorComparison

/-!
# Canonical evaluation on the literal determinant ideals

Reuse the checked principal evaluation after the exact equality transports
already used by the original geometric norm. The hypotheses identify actual
submodules and their generators; no evaluation injectivity or map scalar
formula is assumed. The arithmetic-curve conjugacy remains a separate gate.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

open ArithCoh.Mumford.FiniteNormSquare

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- A literal ideal equality and its actual nonzero generator suffice for
injectivity of the canonical tensor-dual evaluation. -/
theorem originalTensorDualFraction_injective_of_principalIdeals
    (I J : Submodule R K) (d e : K) (hd : d ≠ 0) (he : e ≠ 0)
    (hI : I = principalDetLine (R := R) d)
    (hJ : J = principalDetLine (R := R) e)
    (g : J) (hg : (g : K) = e) :
    Function.Injective (originalTensorDualFraction I J g) := by
  subst I
  subst J
  have hframe : g = principalDetFrame (R := R) e he 1 := by
    apply Subtype.ext
    simpa only [principalDetFrame,
      LinearEquiv.toSpanNonzeroSingleton_apply, one_smul] using hg
  rw [hframe]
  exact originalTensorDualFraction_principal_injective d e hd he

/-- The original principal normal form transported to the actual ideals
retains the forced deltaP^2/(deltaT*deltaB) scalar on every input. The dual
transport is the inverse dual, exactly as in the geometric producer. -/
theorem originalTensorDualFraction_principalConjugate
    (IT IP IB : Submodule R K) (dT dP dB : K)
    (hT : dT ≠ 0) (hP : dP ≠ 0) (hB : dB ≠ 0)
    (hIT : IT = principalDetLine (R := R) dT)
    (hIP : IP = principalDetLine (R := R) dP)
    (hIB : IB = principalDetLine (R := R) dB)
    (gP : IP) (gB : IB) (hgP : (gP : K) = dP) (hgB : (gB : K) = dB)
    (z : IT ⊗[R] Module.Dual R IP) :
    let qT := LinearEquiv.ofEq IT (principalDetLine (R := R) dT) hIT
    let qP := LinearEquiv.ofEq IP (principalDetLine (R := R) dP) hIP
    let qB := LinearEquiv.ofEq IB (principalDetLine (R := R) dB) hIB
    originalTensorDualFraction IP IB gB
      ((TensorProduct.congr qP qB.symm.dualMap).symm
        (principalPositiveNormMap (R := R) dT dP dB hT hP hB
          ((TensorProduct.congr qT qP.symm.dualMap) z))) =
      (dP ^ 2 / (dT * dB)) * originalTensorDualFraction IT IP gP z := by
  subst IT
  subst IP
  subst IB
  have hframeP : gP = principalDetFrame (R := R) dP hP 1 := by
    apply Subtype.ext
    simpa only [principalDetFrame,
      LinearEquiv.toSpanNonzeroSingleton_apply, one_smul] using hgP
  have hframeB : gB = principalDetFrame (R := R) dB hB 1 := by
    apply Subtype.ext
    simpa only [principalDetFrame,
      LinearEquiv.toSpanNonzeroSingleton_apply, one_smul] using hgB
  dsimp only
  rw [hframeP, hframeB]
  simpa only [LinearEquiv.ofEq_rfl, LinearEquiv.refl_symm,
    LinearEquiv.dualMap_refl, TensorProduct.congr_refl_refl,
    LinearEquiv.refl_apply] using
    originalTensorDualFraction_principalPositiveNorm dT dP dB hT hP hB z

end ArithCoh.Mumford.OriginalS6Divisor
