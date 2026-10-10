module

public import RequestProject.Archimedean.WentworthFourierTransferTraceBound
public import RequestProject.Archimedean.WentworthFourierLpBridge

set_option autoImplicit false

/-!
# Wentworth 2008 §3: the actual Fourier transfer operator on complete ℓ²

The accepted code proves summability of the scalar TWO-SIDED singular-value
mass of the diagonal transfer factor V (U⁻_ε)⁻¹. This module constructs
an ACTUAL bounded continuous linear operator on the complete positive-mode
real Fourier Hilbert space H=lp (fun n:ℕ => ℝ) 2.

The accepted scalar mass is indexed by m=n+1, but the harmonic Hilbert
model reserves n=0 for the CONSTANT mode. Therefore the operator acts as
zero at n=0; at every n>=1 its physical frequency is exactly n and its
one-orientation positive weight is
   w(ε,n)=2 n ε^n/(1-ε^(2n)).
For 0≤ε<1, the two-sided ℓ¹ bound gives an operator norm estimate
   ‖D_ε‖ ≤ 2 ε/(1-ε)^3,
proved via genuine lp² square sums, not a bound postulated about D_ε.

This is the positive/absolute Fourier multiplier on ONE positive-frequency
sector. It does not represent the complete complex ± Fourier circle,
the geometric exterior Dirichlet-to-Neumann operator, a Schatten trace
norm, Fredholm determinant or BFK gluing. All are separate obligations.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthFourierTransferOperator

open ArithCoh.Archimedean.WentworthFourier
open ArithCoh.Archimedean.WentworthHilbert
open ArithCoh.Archimedean.WentworthFourierDomain

/-- Positive singular-value multiplier of one Fourier orientation on
scalar summation indices: index n represents physical frequency n+1.
The already checked `twoSidedTransferSymbolWeight` counts both ±n. -/
def transferAbsWeight (eps : ℝ) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * twoSidedTransferSymbolWeight eps n

/-- Physical positive-frequency multiplier on the *existing* harmonic
Hilbert space: index zero is the CONSTANT mode and must vanish.
All n>=1 act on actual Fourier frequency n. -/
def transferWeight (eps : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else transferAbsWeight eps (n - 1)

@[simp] theorem transferWeight_zero (eps : ℝ) :
    transferWeight eps 0 = 0 := by
  simp [transferWeight]

@[simp] theorem transferWeight_succ (eps : ℝ) (n : ℕ) :
    transferWeight eps (n + 1) = transferAbsWeight eps n := by
  simp [transferWeight]

def transferNormBound (eps : ℝ) : ℝ :=
  2 * eps / (1 - eps)^3

theorem transferAbsWeight_nonneg (eps : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) (n : ℕ) :
    0 ≤ transferAbsWeight eps n :=
  mul_nonneg (by norm_num) (twoSidedTransferSymbolWeight_nonneg eps heps0 heps1 n)

theorem transferNormBound_nonneg (eps : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) :
    0 ≤ transferNormBound eps := by
  have hd : 0 < 1 - eps := sub_pos.mpr heps1
  unfold transferNormBound
  positivity

/-- The one-sector weights are summable; no abstract nuclearity
assumption is used. -/
theorem transferAbsWeight_summable (eps : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) :
    Summable (transferAbsWeight eps) := by
  unfold transferAbsWeight
  exact (twoSidedTransferSymbolWeight_summable eps heps0 heps1).mul_left (1 / 2 : ℝ)

/-- The scalar total two-sided trace mass controls every individual
one-sector coefficient. The factor 1/2 is essential. -/
theorem transferAbsWeight_le_normBound (eps : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) (n : ℕ) :
    transferAbsWeight eps n ≤ transferNormBound eps := by
  have hsingle : twoSidedTransferSymbolWeight eps n ≤
      ∑' k : ℕ, twoSidedTransferSymbolWeight eps k := by
    have hsum :
        (∑ k ∈ ({n} : Finset ℕ), twoSidedTransferSymbolWeight eps k) ≤
          ∑' k : ℕ, twoSidedTransferSymbolWeight eps k :=
      Summable.sum_le_tsum {n}
        (fun k hk => twoSidedTransferSymbolWeight_nonneg eps heps0 heps1 k)
        (twoSidedTransferSymbolWeight_summable eps heps0 heps1)
    simpa using hsum
  have htotal := (twoSidedTransferSymbolWeight_tsum_bound eps heps0 heps1).2
  calc
    transferAbsWeight eps n ≤
        (1 / 2 : ℝ) * (∑' k : ℕ, twoSidedTransferSymbolWeight eps k) :=
      mul_le_mul_of_nonneg_left hsingle (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (4 * eps / (1 - eps)^3) :=
      mul_le_mul_of_nonneg_left htotal (by norm_num)
    _ = transferNormBound eps := by
      unfold transferNormBound
      ring

/-- The physical positive-frequency weight has no constant-mode component. -/
theorem transferWeight_nonneg (eps : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) (n : ℕ) :
    0 ≤ transferWeight eps n := by
  cases n with
  | zero => simp
  | succ m =>
      simpa only [Nat.succ_eq_add_one, transferWeight_succ] using
        transferAbsWeight_nonneg eps heps0 heps1 m

theorem transferWeight_le_normBound (eps : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) (n : ℕ) :
    transferWeight eps n ≤ transferNormBound eps := by
  cases n with
  | zero =>
      simpa using transferNormBound_nonneg eps heps0 heps1
  | succ m =>
      simpa only [Nat.succ_eq_add_one, transferWeight_succ] using
        transferAbsWeight_le_normBound eps heps0 heps1 m

/-- The actually constructed positive multiplier acting on raw Fourier
coefficients, vanishing on the constant mode. -/
def transferRaw (eps : ℝ) (f : ℕ → ℝ) : ℕ → ℝ :=
  fun n => transferWeight eps n * f n

theorem transferRaw_sq_le (eps : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1)
    (f : ℕ → ℝ) (n : ℕ) :
    (transferRaw eps f n)^2 ≤ (transferNormBound eps * f n)^2 := by
  have ha0 := transferWeight_nonneg eps heps0 heps1 n
  have ha1 := transferWeight_le_normBound eps heps0 heps1 n
  have hb0 := transferNormBound_nonneg eps heps0 heps1
  have hs : (transferWeight eps n)^2 ≤ (transferNormBound eps)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (add_nonneg ha0 hb0)]
  change (transferWeight eps n * f n)^2 ≤
    (transferNormBound eps * f n)^2
  simp only [mul_pow]
  exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)

/-- The Fourier transfer factor genuinely maps all ℓ² to ℓ². -/
theorem transferRaw_squareSummable (eps : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) (f : H) :
    SquareSummable (transferRaw eps (fun n => f n)) := by
  have hC : Summable (fun n : ℕ => (transferNormBound eps * f n)^2) := by
    have h := (hilbert_squareSummable f).mul_left ((transferNormBound eps)^2)
    simpa only [mul_pow] using h
  exact Summable.of_nonneg_of_le
    (fun n => sq_nonneg _) (transferRaw_sq_le eps heps0 heps1 _) hC

def transferHilbert (eps : ℝ) (heps0 : 0 ≤ eps)
    (heps1 : eps < 1) (f : H) : H :=
  ⟨transferRaw eps (fun n => f n),
    (memℓp_two_iff_squareSummable _).2
      (transferRaw_squareSummable eps heps0 heps1 f)⟩

@[simp] theorem transferHilbert_apply (eps : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1)
    (f : H) (n : ℕ) :
    transferHilbert eps heps0 heps1 f n = transferWeight eps n * f n := rfl

theorem transferHilbert_norm_le (eps : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) (f : H) :
    ‖transferHilbert eps heps0 heps1 f‖ ≤
      transferNormBound eps * ‖f‖ := by
  have hC : Summable (fun n : ℕ => (transferNormBound eps * f n)^2) := by
    have h := (hilbert_squareSummable f).mul_left ((transferNormBound eps)^2)
    simpa only [mul_pow] using h
  have hsum : (∑' n : ℕ, (transferRaw eps (fun n => f n) n)^2) ≤
      ∑' n : ℕ, (transferNormBound eps * f n)^2 :=
    (transferRaw_squareSummable eps heps0 heps1 f).tsum_le_tsum
      (transferRaw_sq_le eps heps0 heps1 _) hC
  have hscale : (∑' n : ℕ, (transferNormBound eps * f n)^2) =
      (transferNormBound eps)^2 * (∑' n : ℕ, (f n)^2) := by
    simp_rw [mul_pow]
    rw [tsum_mul_left]
  have hs : ‖transferHilbert eps heps0 heps1 f‖^2 ≤
      (transferNormBound eps * ‖f‖)^2 := by
    rw [norm_sq_eq_energy (transferHilbert eps heps0 heps1 f),
      mul_pow, norm_sq_eq_energy f]
    simpa only [transferHilbert_apply] using hsum.trans_eq hscale
  have hbound := transferNormBound_nonneg eps heps0 heps1
  nlinarith [norm_nonneg (transferHilbert eps heps0 heps1 f),
    norm_nonneg f, mul_nonneg hbound (norm_nonneg f)]

def transferLinear (eps : ℝ) (heps0 : 0 ≤ eps)
    (heps1 : eps < 1) : H →ₗ[ℝ] H where
  toFun := transferHilbert eps heps0 heps1
  map_add' := by
    intro f g
    apply lp.ext
    funext n
    simp only [transferHilbert_apply, lp.coeFn_add, Pi.add_apply]
    ring
  map_smul' := by
    intro a f
    apply lp.ext
    funext n
    simp only [transferHilbert_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The genuine continuous linear positive one-sector Fourier
transfer operator, not a list of scalar estimates. -/
def transferCLM (eps : ℝ) (heps0 : 0 ≤ eps)
    (heps1 : eps < 1) : H →L[ℝ] H :=
  (transferLinear eps heps0 heps1).mkContinuous
    (transferNormBound eps) (by
      intro f
      simpa using transferHilbert_norm_le eps heps0 heps1 f)

@[simp] theorem transferCLM_apply (eps : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) (f : H) (n : ℕ) :
    (transferCLM eps heps0 heps1 f) n =
      transferWeight eps n * f n := rfl

/-- The two-sided ℓ¹ weight implies an actual one-orientation
operator-norm bound. This is not yet a trace-ideal norm. -/
theorem transferCLM_opNorm_le (eps : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) :
    ‖transferCLM eps heps0 heps1‖ ≤ transferNormBound eps := by
  apply (transferCLM eps heps0 heps1).opNorm_le_bound
    (transferNormBound_nonneg eps heps0 heps1)
  intro f
  simpa [transferCLM, transferLinear] using
    transferHilbert_norm_le eps heps0 heps1 f

/-- Scalar identification with Wentworth's exact U⁻ Fourier factor:
for physical n>=1 the singular value is the constructed positive weight. -/
theorem transferAbsWeight_eq_abs_uMinus (eps : ℝ)
    (heps : 0 < eps) (heps1 : eps < 1) (n : ℕ) :
    transferAbsWeight eps n =
      |(n.succ : ℝ) / uMinus (eps ^ n.succ) (eps ^ n.succ)⁻¹| := by
  rw [transferAbsWeight, twoSidedTransferSymbolWeight_eq_uMinus eps heps heps1 n]
  ring

/-- Correct physical indexing: the one-sector transfer operator is zero on
the harmonic model's CONSTANT mode. This is essential before composition
with the previously constructed full harmonic inverse. -/
theorem transferCLM_constant_zero (eps : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) (f : H) :
    (transferCLM eps heps0 heps1 f) 0 = 0 := by
  simp [transferCLM_apply, transferWeight_zero]

/-- Exact source Fourier multiplier for every nonconstant frequency n. -/
theorem transferWeight_eq_abs_uMinus (eps : ℝ)
    (heps : 0 < eps) (heps1 : eps < 1) (n : ℕ) (hn : n ≠ 0) :
    transferWeight eps n =
      |(n : ℝ) / uMinus (eps ^ n) (eps ^ n)⁻¹| := by
  cases n with
  | zero => contradiction
  | succ k =>
      simpa only [Nat.succ_eq_add_one, transferWeight_succ] using
        transferAbsWeight_eq_abs_uMinus eps heps heps1 k

end ArithCoh.Archimedean.WentworthFourierTransferOperator

end
