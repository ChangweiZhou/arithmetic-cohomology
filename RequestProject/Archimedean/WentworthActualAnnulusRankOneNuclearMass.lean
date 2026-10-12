module

public import RequestProject.Archimedean.WentworthForwardSignedHaarAnnulusDiagonal
public import RequestProject.Archimedean.WentworthGeometricTransferRankOneAdjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Group.InfiniteSum

set_option autoImplicit false

/-!
# Literal rank-ONE nuclear mass for the physical two-sided annulus diagonal

Previously A_epsilon was a norm-summable series of rank-TWO signed
Haar blocks. This is enough for boundedness but a trace-nuclear
witness should count the two individual signed rank-one operators,
NOT only the operator norm of their SUM.

We split each of the ACTUAL positive and negative signed Haar
blocks into its one-dimensional Hilbert rank-one projection,
calculate their separate exact operator norms, and prove

 sum_n (||A_n,+|| + ||A_n,-||)
     <= 4 epsilon² / (1-epsilon)³.

The total rank-one operator sum equals the previously constructed
full physical annulus diagonal A_epsilon, and the zero-frequency
mode is still omitted. Unlike a Schatten-1 API, this is an
explicit concrete absolutely summable decomposition and nuclear
mass estimate, not a claimed Fredholm determinant theorem.

All objects act on the SAME original complex probability-Haar
L² circle, with both Fourier orientations present.

SOURCE ONLY; no Lean/lake compilation, CI, or axiom audit.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthForward

open ArithCoh.Archimedean.WentworthCircle
open ArithCoh.Archimedean.WentworthFourier
open ArithCoh.Archimedean.WentworthFourierTransferOperator
open InnerProductSpace

/-- The exact positive frequency m=n+1 one-dimensional physical
annulus diagonal operator; it is on the ORIGINAL complex Haar H. -/
def signedHaarAnnulusRankOnePlus
    (eps : ℝ) (n : ℕ) : H →L[ℂ] H :=
  ((eps^n.succ * transferAbsWeight eps n : ℝ) : ℂ) •
    rankOne ℂ (mode (n.succ : ℤ)) (mode (n.succ : ℤ))

/-- The independent ORIGINAL negative signed Fourier counterpart. -/
def signedHaarAnnulusRankOneMinus
    (eps : ℝ) (n : ℕ) : H →L[ℂ] H :=
  ((eps^n.succ * transferAbsWeight eps n : ℝ) : ℂ) •
    rankOne ℂ (mode (-(n.succ : ℤ))) (mode (-(n.succ : ℤ)))

/-- The old rank-two diagonal operator is exactly the SUM of
its two individual signed Haar rank-one Hilbert operators. -/
theorem signedHaarAnnulusDiagonalTerm_eq_rankOne_pair
    (eps : ℝ) (n : ℕ) :
    signedHaarAnnulusDiagonalTerm eps n =
      signedHaarAnnulusRankOnePlus eps n +
      signedHaarAnnulusRankOneMinus eps n := by
  rw [signedHaarAnnulusDiagonalTerm_rankOne]
  unfold signedHaarAnnulusRankOnePlus signedHaarAnnulusRankOneMinus
  rw [smul_add]

/-- The individual signed rank-one operator norm is exactly
its nonnegative physical Fourier weight, retaining multiplicity. -/
theorem signedHaarAnnulusRankOnePlus_norm_eq
    (eps : ℝ) (heps0 : 0 ≤ eps) (heps1 : eps < 1)
    (n : ℕ) :
    ‖signedHaarAnnulusRankOnePlus eps n‖ =
      eps^n.succ * transferAbsWeight eps n := by
  have hWeight : 0 ≤ transferAbsWeight eps n :=
    transferAbsWeight_nonneg eps heps0 heps1 n
  have hPow : 0 ≤ eps^n.succ := pow_nonneg heps0 _
  have hNonneg :
      0 ≤ eps^n.succ * transferAbsWeight eps n :=
    mul_nonneg hPow hWeight
  have hMode : ‖mode (n.succ : ℤ)‖ = 1 :=
    fourierBasis.orthonormal.norm_eq_one _
  unfold signedHaarAnnulusRankOnePlus
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hNonneg, norm_rankOne, hMode]
  ring

theorem signedHaarAnnulusRankOneMinus_norm_eq
    (eps : ℝ) (heps0 : 0 ≤ eps) (heps1 : eps < 1)
    (n : ℕ) :
    ‖signedHaarAnnulusRankOneMinus eps n‖ =
      eps^n.succ * transferAbsWeight eps n := by
  have hWeight : 0 ≤ transferAbsWeight eps n :=
    transferAbsWeight_nonneg eps heps0 heps1 n
  have hPow : 0 ≤ eps^n.succ := pow_nonneg heps0 _
  have hNonneg :
      0 ≤ eps^n.succ * transferAbsWeight eps n :=
    mul_nonneg hPow hWeight
  have hMode : ‖mode (-(n.succ : ℤ))‖ = 1 :=
    fourierBasis.orthonormal.norm_eq_one _
  unfold signedHaarAnnulusRankOneMinus
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hNonneg, norm_rankOne, hMode]
  ring

/-- Both positive and negative rank-one singular-value masses
are counted SEPARATELY, not by the norm of a rank-two sum. -/
theorem signedHaarAnnulusRankOne_pair_mass_le
    (eps : ℝ) (heps0 : 0 ≤ eps) (heps1 : eps < 1)
    (n : ℕ) :
    ‖signedHaarAnnulusRankOnePlus eps n‖ +
    ‖signedHaarAnnulusRankOneMinus eps n‖ ≤
      eps * twoSidedTransferSymbolWeight eps n := by
  rw [signedHaarAnnulusRankOnePlus_norm_eq eps heps0 heps1,
      signedHaarAnnulusRankOneMinus_norm_eq eps heps0 heps1]
  have hp : 0 ≤ eps^n.succ := pow_nonneg heps0 _
  have hW : 0 ≤ transferAbsWeight eps n :=
    transferAbsWeight_nonneg eps heps0 heps1 n
  have hPow : eps^n.succ ≤ eps :=
    radial_pow_succ_le eps heps0 heps1 n
  have hTwo :
      twoSidedTransferSymbolWeight eps n =
        2 * transferAbsWeight eps n := by
    unfold transferAbsWeight
    ring
  rw [hTwo]
  have hMul := mul_le_mul_of_nonneg_right hPow hW
  nlinarith

/-- Summable total norms of the INDIVIDUAL original positive
and negative rank-one Hilbert operators. -/
theorem signedHaarAnnulusRankOne_pair_mass_summable
    (eps : ℝ) (heps0 : 0 ≤ eps) (heps1 : eps < 1) :
    Summable (fun n : ℕ =>
      ‖signedHaarAnnulusRankOnePlus eps n‖ +
      ‖signedHaarAnnulusRankOneMinus eps n‖) :=
  Summable.of_nonneg_of_le
    (fun n => add_nonneg (norm_nonneg _) (norm_nonneg _))
    (signedHaarAnnulusRankOne_pair_mass_le eps heps0 heps1)
    ((twoSidedTransferSymbolWeight_summable eps heps0 heps1).mul_left eps)

/-- TRUE rank-one nuclear presentation mass of the physical
diagonal annulus operator, including BOTH original signs,
is O(epsilon²), with the same original physical radius. -/
theorem signedHaarAnnulusRankOne_mass_le
    (eps : ℝ) (heps0 : 0 ≤ eps) (heps1 : eps < 1) :
    (∑' n : ℕ,
      (‖signedHaarAnnulusRankOnePlus eps n‖ +
       ‖signedHaarAnnulusRankOneMinus eps n‖)) ≤
      4 * eps^2/(1-eps)^3 := by
  have hMass :=
    (signedHaarAnnulusRankOne_pair_mass_summable
      eps heps0 heps1).tsum_le_tsum
      (signedHaarAnnulusRankOne_pair_mass_le eps heps0 heps1)
      ((twoSidedTransferSymbolWeight_summable
        eps heps0 heps1).mul_left eps)
  calc
    _ ≤ ∑' n : ℕ, eps * twoSidedTransferSymbolWeight eps n :=
      hMass
    _ = eps * (∑' n : ℕ, twoSidedTransferSymbolWeight eps n) := by
      rw [tsum_mul_left]
    _ ≤ eps * (4*eps/(1-eps)^3) :=
      mul_le_mul_of_nonneg_left
        (twoSidedTransferSymbolWeight_tsum_bound
          eps heps0 heps1).2 heps0
    _ = 4 * eps^2/(1-eps)^3 := by ring

/-- The TWO individual rank-one operator sums exactly reconstruct
the previously constructed physical signed-Haar annulus diagonal. -/
theorem signedHaarAnnulusRankOne_tsum_eq_operator
    (eps : ℝ) :
    (∑' n : ℕ,
      (signedHaarAnnulusRankOnePlus eps n +
       signedHaarAnnulusRankOneMinus eps n)) =
    signedHaarAnnulusDiagonalTotal eps := by
  unfold signedHaarAnnulusDiagonalTotal
  apply tsum_congr
  intro n
  exact (signedHaarAnnulusDiagonalTerm_eq_rankOne_pair eps n).symm

end ArithCoh.Archimedean.WentworthForward
end
