module

public import RequestProject.Archimedean.WentworthCircleFourier
public import RequestProject.Archimedean.WentworthForwardSignedHaarAnnulusDiagonal
public import Mathlib.Analysis.Normed.Group.InfiniteSum

set_option autoImplicit false

/-!
# Full signed-Haar Fourier coefficient commutes with operator-valued tsum

The actual Wentworth geometric transfer and the extra annulus
diagonal are both literal infinite sums of bounded complex-linear
operators on the genuine two-sided Haar H=L²(S¹,complex). To
identify their Fourier symbols with the original geometric normal
one needs to move the ORIGINAL signed complex Fourier coefficient
past BOTH operator evaluation and the norm-convergent tsum.

This file constructs those two continuous linear maps explicitly,
rather than assuming interchange of an unbounded distributional
boundary trace with an infinite sum. The result is generic and
immediately applies to the new physical annulus operator.

SOURCE ONLY. No Lean/lake compilation or recursive axiom audit.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthForward

open ArithCoh.Archimedean.WentworthCircle

/-- Actual n-th Fourier coordinate as a complex continuous
linear functional on probability-Haar L²; continuity comes
from the PREVIOUSLY proved actual Fourier transform. -/
def signedHaarCoefficientCLM (n : ℤ) : H →L[ℂ] ℂ where
  toFun := fun f => coeff f n
  map_add' := by
    intro f g
    exact coeff_add f g n
  map_smul' := by
    intro c f
    simpa only [smul_eq_mul, RingHom.id_apply] using
      (coeff_smul c f n)
  cont := continuous_coeff n

@[simp] theorem signedHaarCoefficientCLM_apply
    (n : ℤ) (f : H) :
    signedHaarCoefficientCLM n f = coeff f n := rfl

/-- Evaluation of a bounded COMPLEX linear operator on one
genuine Haar vector is itself a continuous complex-linear map
from the complete bounded-operator Banach space into H. -/
def signedHaarOperatorEvaluationLinear (f : H) :
    (H →L[ℂ] H) →ₗ[ℂ] H where
  toFun := fun T => T f
  map_add' := by
    intro T U
    simp only [ContinuousLinearMap.add_apply]
  map_smul' := by
    intro c T
    simp only [ContinuousLinearMap.smul_apply, RingHom.id_apply]

def signedHaarOperatorEvaluationCLM (f : H) :
    (H →L[ℂ] H) →L[ℂ] H :=
  (signedHaarOperatorEvaluationLinear f).mkContinuous ‖f‖ (by
    intro T
    simpa only [mul_comm] using T.le_opNorm f)

@[simp] theorem signedHaarOperatorEvaluationCLM_apply
    (f : H) (T : H →L[ℂ] H) :
    signedHaarOperatorEvaluationCLM f T = T f := rfl

/-- No unproved Fubini step: both evaluation and the actual
probability-Haar Fourier coefficient are continuous linear.
Consequently any operator-NORM-summable signed-Haar series can
be evaluated on a vector and a Fourier mode termwise. -/
theorem signedHaar_coeff_operator_tsum
    (S : ℕ → (H →L[ℂ] H))
    (hS : Summable S) (f : H) (n : ℤ) :
    coeff ((∑' k : ℕ, S k) f) n =
      ∑' k : ℕ, coeff ((S k) f) n := by
  let E : (H →L[ℂ] H) →L[ℂ] ℂ :=
    (signedHaarCoefficientCLM n).comp
      (signedHaarOperatorEvaluationCLM f)
  have h := E.map_tsum hS
  simpa only [E, ContinuousLinearMap.comp_apply,
      signedHaarOperatorEvaluationCLM_apply,
      signedHaarCoefficientCLM_apply] using h

/-- The literal physical annulus signed-Haar diagonal series
can be read coefficientwise. Both signs are retained and the
series is genuinely operator-norm summable. -/
theorem signedHaarAnnulusDiagonalTotal_coeff_tsum
    (eps : ℝ) (heps0 : 0 ≤ eps) (heps1 : eps < 1)
    (f : H) (n : ℤ) :
    coeff (signedHaarAnnulusDiagonalTotal eps f) n =
      ∑' k : ℕ,
        coeff ((signedHaarAnnulusDiagonalTerm eps k) f) n := by
  have hOp : Summable (signedHaarAnnulusDiagonalTerm eps) :=
    Summable.of_norm_bounded
      (signedHaarAnnulusDiagonalTerm_norm_summable
        eps heps0 heps1)
      (fun k => le_refl _)
  exact signedHaar_coeff_operator_tsum
    (signedHaarAnnulusDiagonalTerm eps) hOp f n

/-- Each original signed rank-one diagonal summand has NO
constant Fourier output, since the physical frequencies are
strictly positive and negative integers n+1. -/
theorem signedHaarAnnulusDiagonalTerm_coeff_zero
    (eps : ℝ) (k : ℕ) (f : H) :
    coeff ((signedHaarAnnulusDiagonalTerm eps k) f) 0 = 0 := by
  rw [signedHaarAnnulusDiagonalTerm,
      ContinuousLinearMap.smul_apply, coeff_smul,
      signedTwoModeTransfer, ContinuousLinearMap.smul_apply, coeff_smul,
      signedTwoModeProjector_apply, coeff_add, coeff_smul, coeff_smul]
  simp only [coeff_mode]
  rw [if_neg (by omega), if_neg (by omega)]
  simp

/-- The COMPLETE physical annulus diagonal operator vanishes
in the ORIGINAL complex-Haar zero Fourier output, not merely
in a detached positive-sector multiplier. -/
theorem signedHaarAnnulusDiagonalTotal_coeff_zero
    (eps : ℝ) (heps0 : 0 ≤ eps) (heps1 : eps < 1)
    (f : H) :
    coeff (signedHaarAnnulusDiagonalTotal eps f) 0 = 0 := by
  rw [signedHaarAnnulusDiagonalTotal_coeff_tsum
    eps heps0 heps1 f 0]
  simp only [signedHaarAnnulusDiagonalTerm_coeff_zero, tsum_zero]

end ArithCoh.Archimedean.WentworthForward
end
