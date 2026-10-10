module

public import RequestProject.Archimedean.WentworthFourierTransferNuclearCore
public import Mathlib.Topology.Algebra.InfiniteSum.Module

set_option autoImplicit false

/-!
# Wentworth §3: identify the norm-summable rank-one series with the
# literal Fourier transfer CLM

The preceding nuclear core constructs rank-one coordinate maps P_n on
actual real lp² and proves absolute summability of w_ε(n) P_n in the
Banach algebra of continuous linear endomorphisms. Here we identify
the resulting *operator* tsum by its coordinates, using continuous
linear evaluations to commute the actual operator-valued tsum with
evaluation on a Fourier vector and on an individual coefficient.

The intended endpoint is the honest operator identity

  ∑' n, [w_ε(n) P_n] = transferCLM ε.

This is a concrete rank-one presentation of the positive single-sector
transfer operator, NOT a completed Schatten-1 normed ideal. We do not
apply trace/determinant continuity to the series.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthFourierTransferOperator

open ArithCoh.Archimedean.WentworthHilbert
open ContinuousLinearMap

/-- Coordinate evaluation on the complete real Fourier lp² as a
genuine linear map, rather than an unbounded raw evaluation. -/
def coordinateLinear (m : ℕ) : H →ₗ[ℝ] ℝ where
  toFun := fun f => f m
  map_add' := by
    intro f g
    simp only [lp.coeFn_add, Pi.add_apply]
  map_smul' := by
    intro a f
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

theorem coordinateLinear_norm_le (m : ℕ) (f : H) :
    ‖coordinateLinear m f‖ ≤ ‖f‖ := by
  exact lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) f m

def coordinateCLM (m : ℕ) : H →L[ℝ] ℝ :=
  (coordinateLinear m).mkContinuous 1 (by
    intro f
    simpa using coordinateLinear_norm_le m f)

@[simp] theorem coordinateCLM_apply (m : ℕ) (f : H) :
    coordinateCLM m f = f m := rfl

/-- Evaluation of a bounded operator on one fixed Fourier vector is
itself continuous linear, with bound ‖f‖. -/
def operatorEvaluationLinear (f : H) :
    (H →L[ℝ] H) →ₗ[ℝ] H where
  toFun := fun T => T f
  map_add' := by
    intro T U
    simp only [ContinuousLinearMap.add_apply]
  map_smul' := by
    intro a T
    simp only [ContinuousLinearMap.smul_apply, RingHom.id_apply]

def operatorEvaluationCLM (f : H) :
    (H →L[ℝ] H) →L[ℝ] H :=
  (operatorEvaluationLinear f).mkContinuous ‖f‖ (by
    intro T
    simpa only [mul_comm] using T.le_opNorm f)

@[simp] theorem operatorEvaluationCLM_apply
    (f : H) (T : H →L[ℝ] H) :
    operatorEvaluationCLM f T = T f := rfl

/-- Both evaluations are genuinely continuous, so they commute with
the operator-valued `tsum`. This is where the complete Banach
operator structure is used. -/
theorem transferOneMode_tsum_coordinate (eps : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) (f : H) (m : ℕ) :
    ((∑' n : ℕ, transferOneMode eps n) f) m =
      ∑' n : ℕ, ((transferOneMode eps n) f) m := by
  let eval : (H →L[ℝ] H) →L[ℝ] ℝ :=
    (coordinateCLM m).comp (operatorEvaluationCLM f)
  have hmap := eval.map_tsum (transferOneMode_operator_summable eps heps0 heps1)
  simpa only [eval, ContinuousLinearMap.comp_apply,
    coordinateCLM_apply, operatorEvaluationCLM_apply] using hmap

/-- Each rank-one term contributes only to its own physical
frequency, including the vanishing n=0 constant coefficient. -/
theorem transferOneMode_coordinate (eps : ℝ)
    (n m : ℕ) (f : H) :
    ((transferOneMode eps n) f) m =
      if n = m then transferWeight eps m * f m else 0 := by
  classical
  by_cases h : n = m
  · subst n
    simp [transferOneMode, oneModeCLM_apply, lp.single_apply,
      Pi.single_eq_same, smul_eq_mul]
  · have hmn : m ≠ n := Ne.symm h
    simp [transferOneMode, oneModeCLM_apply, lp.single_apply,
      Pi.single_eq_of_ne hmn, h, smul_eq_mul]

/-- The actual sum of the operator-valued rank-one series acts
coordinatewise by the source's exact Fourier transfer weight. -/
theorem transferOneMode_tsum_apply (eps : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) (f : H) (m : ℕ) :
    ((∑' n : ℕ, transferOneMode eps n) f) m =
      transferWeight eps m * f m := by
  rw [transferOneMode_tsum_coordinate eps heps0 heps1 f m]
  simp only [transferOneMode_coordinate]
  simp

/-- The constructed diagonal Fourier transfer operator is IDENTICAL
to an absolutely convergent rank-one series in operator norm. This
does not assert a trace-class norm or a Fredholm determinant. -/
theorem transferOneMode_tsum_eq_transferCLM (eps : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) :
    (∑' n : ℕ, transferOneMode eps n) = transferCLM eps heps0 heps1 := by
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext m
  exact (transferOneMode_tsum_apply eps heps0 heps1 f m).trans
    (transferCLM_apply eps heps0 heps1 f m).symm

end ArithCoh.Archimedean.WentworthFourierTransferOperator

end
