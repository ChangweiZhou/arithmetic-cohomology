module

public import RequestProject.Archimedean.WentworthFourierTransferOperator
public import Mathlib.Analysis.Normed.Group.InfiniteSum

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# Wentworth §3: a constructive rank-one nuclear presentation on Fourier ℓ²

The genuine positive-frequency transfer CLM in the preceding module is
diagonal with weight w_ε(n) and is zero on the constant mode n=0.
Here we construct the REAL rank-one Fourier coordinate projectors

    P_n : ℓ² →L[ℝ] ℓ²,   P_n(f)=f_n e_n,   ‖P_n‖ ≤ 1,

as continuous maps, not arbitrary rank-one symbols.

The weighted operators w_ε(n) P_n satisfy
    ∑_n ‖w_ε(n) P_n‖ ≤ ∑_n w_ε(n) < ∞,
and their operator-valued series is norm-summable in the complete
Banach space of continuous linear endomorphisms.

This is a concrete norm-summable rank-one *presentation*.
It is NOT a formalized Schatten-1 ideal, a Fredholm determinant,
or an operator trace and does not replace the geometric DtN theorem.

The next step is to prove equality of this operator-valued series
with the earlier constructed diagonal transferCLM by testing each
Fourier coordinate, then extend from one positive real sector to
the full two-sign complex boundary circle.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthFourierTransferOperator

open ArithCoh.Archimedean.WentworthHilbert
open ArithCoh.Archimedean.WentworthFourier

/-- Actual Fourier rank-one projector on the complete real lp²,
using Mathlib's pre-existing one-coordinate `lp.single` constructor. -/
def oneModeLinear (n : ℕ) : H →ₗ[ℝ] H where
  toFun := fun f => lp.single (2 : ENNReal) n (f n)
  map_add' := by
    intro f g
    simpa only [lp.coeFn_add, Pi.add_apply] using
      (lp.single_add (E := fun _ : ℕ => ℝ) (2 : ENNReal) n (f n) (g n))
  map_smul' := by
    intro c f
    simpa only [lp.coeFn_smul, Pi.smul_apply] using
      (lp.single_smul (E := fun _ : ℕ => ℝ) (2 : ENNReal) n c (f n))

/-- The coordinate projection's norm estimate comes directly from
Mathlib's one-mode norm and `lp.norm_apply_le_norm`, not a new norm
postulate about the Fourier projector. -/
theorem oneModeLinear_norm_le (n : ℕ) (f : H) :
    ‖oneModeLinear n f‖ ≤ ‖f‖ := by
  have happly : oneModeLinear n f = lp.single (2 : ENNReal) n (f n) := rfl
  have hnorm := lp.norm_single (E := fun _ : ℕ => ℝ)
      (by norm_num : (0 : ENNReal) < 2) n (f n)
  calc
    ‖oneModeLinear n f‖ = ‖lp.single (2 : ENNReal) n (f n)‖ :=
      congrArg norm happly
    _ = ‖f n‖ := hnorm
    _ ≤ ‖f‖ := lp.norm_apply_le_norm
      (by norm_num : (2 : ENNReal) ≠ 0) f n

/-- Actual continuous real-linear projection onto the n-th coordinate. -/
def oneModeCLM (n : ℕ) : H →L[ℝ] H :=
  (oneModeLinear n).mkContinuous 1 (by
    intro f
    simpa using oneModeLinear_norm_le n f)

@[simp] theorem oneModeCLM_apply (n : ℕ) (f : H) :
    oneModeCLM n f = lp.single (2 : ENNReal) n (f n) := rfl

theorem oneModeCLM_opNorm_le_one (n : ℕ) :
    ‖oneModeCLM n‖ ≤ 1 := by
  apply (oneModeCLM n).opNorm_le_bound (by norm_num)
  intro f
  simpa [oneModeCLM, oneModeLinear] using oneModeLinear_norm_le n f

/-- The previously constructed weight function is ℓ¹ in PHYSICAL
frequency indexing, with n=0 a zero constant Fourier coefficient. -/
theorem transferWeight_summable (eps : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) :
    Summable (transferWeight eps) := by
  apply (summable_nat_add_iff 1).mp
  simpa only [Nat.succ_eq_add_one, transferWeight_succ] using
    transferAbsWeight_summable eps heps0 heps1

/-- The constant-mode correction is zero, so the physical-frequency
one-sector total sum equals the shifted positive-mode scalar sum. -/
theorem transferWeight_tsum_eq_abs_tsum (eps : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) :
    (∑' n : ℕ, transferWeight eps n) =
      ∑' n : ℕ, transferAbsWeight eps n := by
  have h := (transferWeight_summable eps heps0 heps1).tsum_eq_zero_add
  simpa only [transferWeight_zero, zero_add,
    Nat.succ_eq_add_one, transferWeight_succ] using h

/-- Explicit one-sector ℓ¹ mass bound, with zero constant mode. -/
theorem transferWeight_tsum_le_normBound (eps : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) :
    (∑' n : ℕ, transferWeight eps n) ≤ transferNormBound eps := by
  rw [transferWeight_tsum_eq_abs_tsum eps heps0 heps1]
  have htotal := (twoSidedTransferSymbolWeight_tsum_bound eps heps0 heps1).2
  calc
    (∑' n : ℕ, transferAbsWeight eps n) =
        (1 / 2 : ℝ) * (∑' n : ℕ,
          twoSidedTransferSymbolWeight eps n) := by
      simp only [transferAbsWeight]
      rw [tsum_mul_left]
    _ ≤ (1 / 2 : ℝ) * (4 * eps / (1 - eps)^3) :=
      mul_le_mul_of_nonneg_left htotal (by norm_num)
    _ = transferNormBound eps := by
      unfold transferNormBound
      ring

/-- Construct one rank-one weighted Fourier term at every physical mode. -/
def transferOneMode (eps : ℝ) (n : ℕ) : H →L[ℝ] H :=
  transferWeight eps n • oneModeCLM n

@[simp] theorem transferOneMode_zero (eps : ℝ) :
    transferOneMode eps 0 = 0 := by
  simp [transferOneMode, transferWeight_zero]

theorem transferOneMode_norm_le (eps : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) (n : ℕ) :
    ‖transferOneMode eps n‖ ≤ transferWeight eps n := by
  have hw := transferWeight_nonneg eps heps0 heps1 n
  rw [transferOneMode, norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
  calc
    transferWeight eps n * ‖oneModeCLM n‖ ≤
        transferWeight eps n * 1 :=
      mul_le_mul_of_nonneg_left (oneModeCLM_opNorm_le_one n) hw
    _ = transferWeight eps n := mul_one _

/-- The rank-one term norms are bounded by an explicit, already
kernel-checked positive summable scalar sequence. -/
theorem transferOneMode_norm_summable (eps : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) :
    Summable (fun n : ℕ => ‖transferOneMode eps n‖) :=
  Summable.of_nonneg_of_le (fun n => norm_nonneg _)
    (transferOneMode_norm_le eps heps0 heps1)
    (transferWeight_summable eps heps0 heps1)

/-- Consequently the actual Fourier rank-one operator series is
absolutely summable in the complete real Banach space of operators. -/
theorem transferOneMode_operator_summable (eps : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) :
    Summable (transferOneMode eps) :=
  Summable.of_norm_bounded
    (transferWeight_summable eps heps0 heps1)
    (transferOneMode_norm_le eps heps0 heps1)

/-- A numerical certificate for the nuclear presentation:
the sum of the individual bounded-operator norms does not exceed
the (correctly indexed) scalar ℓ¹ mass. This is not a formal trace norm. -/
theorem transferOneMode_total_norm_le (eps : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) :
    (∑' n : ℕ, ‖transferOneMode eps n‖) ≤
      (∑' n : ℕ, transferWeight eps n) :=
  (transferOneMode_norm_summable eps heps0 heps1).tsum_le_tsum
    (transferOneMode_norm_le eps heps0 heps1)
    (transferWeight_summable eps heps0 heps1)


/-- The sum of the norms of the literal one-mode bounded operators is
O(ε), independently of any harmonic exterior Q or collar time. -/
theorem transferOneMode_total_norm_le_bound (eps : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) :
    (∑' n : ℕ, ‖transferOneMode eps n‖) ≤ transferNormBound eps := by
  exact (transferOneMode_total_norm_le eps heps0 heps1).trans
    (transferWeight_tsum_le_normBound eps heps0 heps1)

end ArithCoh.Archimedean.WentworthFourierTransferOperator

end
