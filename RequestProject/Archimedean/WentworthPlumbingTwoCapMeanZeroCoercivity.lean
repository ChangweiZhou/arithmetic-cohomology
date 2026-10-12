module

public import RequestProject.Archimedean.WentworthPlumbingTwoCapZeroAndLength
public import RequestProject.Archimedean.WentworthCircleAbsD
public import RequestProject.Archimedean.WentworthCircleAbsDGraph

set_option autoImplicit false

/-!
# Genuine two-sided |D| spectral gap and sewn two-cap small-neck coercivity

The actual probability-Haar complex Fourier |D| operator has a
ONE-DIMENSIONAL zero-frequency kernel. On the orthogonal
mean-zero sector it has sharp spectral gap one:
  ||f||_L2 <= || |D|f ||_L2.

The proof uses the ORIGINAL two-sided signed Fourier isometry
and the maximal weighted H¹ domain. Both signs are retained.
No detached real positive-frequency Hilbert model is used.

For the sewn TWO ORIGINAL compact exterior DtN normal
  N_t^scaled = 2|D| + Q_t,
the previously proved explicit original rank-one mass bound
controls the complete (twisted) two-cap geometric correction.
Whenever that bound is STRICTLY below two, the actual sewn
operator is coercive on the mean-zero sector:

  (2 - massBound) ||f|| <= ||N_t^scaled f||.

This gives injectivity on mean-zero boundary data and excludes
extra zero-frequency-independent null vectors on that sector.
The original constant null vector was proved separately from
original harmonic constants.

This does NOT identify N_t^scaled with the physical global
plumbing-surface jump or prove the positivity of its actual
primed zeta determinant. Those are distinct geometric and
spectral gates.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCircle

open scoped ENNReal

/-- ORIGINAL full complex signed Fourier H¹ has the sharp
mean-zero Poincare estimate. This uses ALL signed integer
frequencies and the genuine Haar probability norm. -/
theorem absD_norm_ge_of_coeff_zero
    (f : absDDomain)
    (hz : coeff f.val 0 = 0) :
    ‖f.val‖ ≤ ‖absD f‖ := by
  have hPointwise (n : ℤ) :
      ‖coeff f.val n‖ ≤ ‖coeff (absD f) n‖ := by
    by_cases hn : n = 0
    · subst n
      rw [hz]
      simp
    · have hNat : 0 < n.natAbs := by
        have hNonzero : n.natAbs ≠ 0 := by
          intro h
          apply hn
          exact (frequency_eq_zero n).mp (by
            change (n.natAbs : ℝ) = 0
            simp [h])
        exact Nat.pos_of_ne_zero hNonzero
      have hFrequency : 1 ≤ frequency n := by
        change (1 : ℝ) ≤ (n.natAbs : ℝ)
        exact_mod_cast hNat
      rw [coeff_absD, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (frequency_nonneg n)]
      calc
        ‖coeff f.val n‖ = 1 * ‖coeff f.val n‖ := (one_mul _).symm
        _ ≤ frequency n * ‖coeff f.val n‖ :=
          mul_le_mul_of_nonneg_right hFrequency (norm_nonneg _)
  have hLp :
      ‖transform f.val‖ ≤ ‖transform (absD f)‖ := by
    apply lp.norm_le_of_forall_sum_le
      (by norm_num : 0 < (2 : ENNReal).toReal)
      (norm_nonneg _)
    intro s
    calc
      (∑ n ∈ s,
        ‖transform f.val n‖^(2 : ENNReal).toReal) ≤
        (∑ n ∈ s,
          ‖transform (absD f) n‖^(2 : ENNReal).toReal) := by
        apply Finset.sum_le_sum
        intro n hn
        exact Real.rpow_le_rpow (norm_nonneg _)
          (hPointwise n) (by norm_num)
      _ ≤ ‖transform (absD f)‖^(2 : ENNReal).toReal :=
        lp.sum_rpow_le_norm_rpow (by norm_num)
          (transform (absD f)) s
  simpa only [transform.norm_map] using hLp

end ArithCoh.Archimedean.WentworthCircle

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

open ArithCoh.Archimedean.WentworthCircle

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)

/-- The two independently original geometric cap corrections
control the deviation of the complete sewn scaled DtN normal
from the exact two-sided Fourier principal symbol. -/
theorem twoCapSewnScaledNormal_meanZero_coercive
    {a : ℝ} (plus minus : OriginalCompactExteriorCap σ a)
    (t : ℂ) (f : absDDomain)
    (hMean : coeff f.val 0 = 0) :
    (2 -
      (twoCapOneSideMassBound (Real.exp (a-plus.b)) +
       twoCapOneSideMassBound (Real.exp (a-minus.b)))) *
        ‖f.val‖ ≤
      ‖twoCapSewnScaledNormal σ plus minus t f‖ := by
  let N : WentworthCircle.H :=
    twoCapSewnScaledNormal σ plus minus t f
  let Q := twoCapSewnQ σ plus minus t
  have hP : ‖f.val‖ ≤ ‖absD f‖ :=
    absD_norm_ge_of_coeff_zero f hMean
  have hDecomp : N = (2 : ℂ) • absD f + Q f.val :=
    twoCapSewnScaledNormal_action σ plus minus t f
  have hMain :
      2 * ‖absD f‖ ≤ ‖N‖ + ‖Q f.val‖ := by
    have hSub : (2 : ℂ) • absD f = N - Q f.val := by
      rw [hDecomp]
      abel
    calc
      2 * ‖absD f‖ = ‖(2 : ℂ) • absD f‖ := by
        rw [norm_smul]
        norm_num
      _ = ‖N - Q f.val‖ := by rw [hSub]
      _ ≤ ‖N‖ + ‖Q f.val‖ := norm_sub_le _ _
  have hQnorm : ‖Q f.val‖ ≤ ‖Q‖ * ‖f.val‖ :=
    Q.le_opNorm f.val
  have hBound := twoCapSewnQ_norm_le σ plus minus t
  have hQ :
      ‖Q f.val‖ ≤
        (twoCapOneSideMassBound (Real.exp (a-plus.b)) +
         twoCapOneSideMassBound (Real.exp (a-minus.b))) *
           ‖f.val‖ :=
    hQnorm.trans
      (mul_le_mul_of_nonneg_right hBound (norm_nonneg _))
  nlinarith

/-- If the EXPLICIT original two-cap nuclear mass budget is
strictly below the spectral gap 2 of 2|D|, then the sewn
operator has NO nonzero null vectors of Fourier mean zero.
This is stronger than simply proving it kills constants.

The hypothesis is quantitative, not an assumed Fredholm
invertibility statement or a primed determinant value. -/
theorem twoCapSewnScaledNormal_meanZero_kernel_trivial
    {a : ℝ} (plus minus : OriginalCompactExteriorCap σ a)
    (t : ℂ) (f : absDDomain)
    (hMean : coeff f.val 0 = 0)
    (hSmall :
      twoCapOneSideMassBound (Real.exp (a-plus.b)) +
        twoCapOneSideMassBound (Real.exp (a-minus.b)) < 2)
    (hKernel : twoCapSewnScaledNormal σ plus minus t f = 0) :
    f.val = 0 := by
  have hCoercive :=
    twoCapSewnScaledNormal_meanZero_coercive
      σ plus minus t f hMean
  rw [hKernel, norm_zero] at hCoercive
  have hPositive :
      0 < (2 -
        (twoCapOneSideMassBound (Real.exp (a-plus.b)) +
         twoCapOneSideMassBound (Real.exp (a-minus.b)))) :=
    sub_pos.mpr hSmall
  have hZero : ‖f.val‖ = 0 := by
    nlinarith [norm_nonneg f.val]
  exact norm_eq_zero.mp hZero

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
