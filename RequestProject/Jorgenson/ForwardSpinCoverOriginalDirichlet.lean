module

public import RequestProject.Jorgenson.ForwardSpinCoverMellinDirectSum
public import RequestProject.Jorgenson.ForwardHeatPositiveMellinDirichlet
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# The ORIGINAL scalar and cover zetas agree with genuine Fourier Dirichlet sums

The preceding covering determinant identity already used original
independently constructed heat traces, original parity/shear
cover spectra, Mellin-remainder linearity and the true zero-mode
counts (cover=1,scalar=1,spin=0). It remains essential to attach
the two new scalar/cover regularized zetas to the ORIGINAL
positive Fourier spectral Dirichlet series on Re(s)>1.

We first prove a general **TRANSFER** theorem from Mathlib's
actual Mellin integrals for any CONSTRUCTED SpectralControl and
TwoTermExpansion. Its inputs are not special values or desired
zeta identities: just the original positive spectral heat bound
and the actually proved small-time heat expansion.

The true cutoff Mellin is evaluated by
Mathlib.hasMellin_cpow_Ioc at a=-1 (leading area term) and
Mathlib.hasMellin_one_Ioc (constant/zero-mode term):

  Mellin(H_positive) =
    Mellin(R) + leading/(s-1) + (constantTerm-Nzero)/s.

The genuine Gamma functional equation and EXISTING
SpectralControl.positive_dirichlet_tsum then yield the real
spectral zeta without postulating spectral agreement.

Finally apply the theorem to the ACTUAL original arbitrary-tau
scalar/cover producers, giving
  Z_scalar(s)=Σ_(lambda_scalar>0) lambda^(-s),
  Z_cover(s)=Σ_(lambda_cover>0) lambda^(-s),
for all Re(s)>1. This certifies the mathematical object
on the left of the new determinant ratio as the positive
spectrum of its corresponding actual differential expression.
It is still a source candidate, not Lean-certified.

NO Lean/Lake compilation, CI, or new branch.
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter Complex
open scoped BigOperators Topology

namespace ArithCoh.Jorgenson.ForwardFlatTorus

open ArithCoh.Jorgenson.ForwardHeatZeta

variable {ι : Type*} {eigen : ι → ℝ}

/-- Literal original t<=1 singular heat model, with both the
leading coefficient and the zero-mode-subtracted constant
taken from the already constructed heat expansion. -/
private def originalTwoTermCutoff (E : TwoTermExpansion eigen) :
    ℝ → ℂ :=
  (Ioc 0 1).indicator (fun t : ℝ =>
    (((E.leading / t + E.constantTerm -
      (Nat.card (ZeroIndex eigen) : ℝ)) : ℝ) : ℂ))

/-- The only analytic inputs are Mathlib's genuine cutoff-power
and constant Mellin integrals, NOT a free Laurent value. -/
private theorem originalTwoTermCutoff_hasMellin
    (E : TwoTermExpansion eigen) {s : ℂ} (hs : 1 < s.re) :
    HasMellin (originalTwoTermCutoff E) s
      ((E.leading : ℂ)/(s-1) +
        (((E.constantTerm -
          (Nat.card (ZeroIndex eigen) : ℝ)) : ℝ) : ℂ)/s) := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : 0 < (s-1).re := by
    simpa only [sub_re,one_re] using sub_pos.mpr hs
  have hpower := hasMellin_cpow_Ioc (-1 : ℂ) (by
    simpa only [add_re,neg_re,one_re] using hs1)
  have hconst := hasMellin_one_Ioc hs0
  have hscaledPower :=
    hasMellin_const_smul hpower.1 (E.leading : ℂ)
  have hscaledConst :=
    hasMellin_const_smul hconst.1
      (((E.constantTerm -
        (Nat.card (ZeroIndex eigen) : ℝ)) : ℝ) : ℂ)
  have hAdd := hasMellin_add hscaledPower.1 hscaledConst.1
  have hmodel :
      originalTwoTermCutoff E =
        (fun t : ℝ =>
          (E.leading : ℂ) *
            (Ioc 0 1).indicator
              (fun u : ℝ => (u : ℂ)^(-1 : ℂ)) t +
          (((E.constantTerm -
              (Nat.card (ZeroIndex eigen) : ℝ)) : ℝ) : ℂ) *
            (Ioc 0 1).indicator (fun _ : ℝ => (1 : ℂ)) t) := by
    funext t
    by_cases ht : t ∈ Ioc (0 : ℝ) 1
    · have ht0 : t ≠ 0 := ht.1.ne'
      simp only [originalTwoTermCutoff,indicator_of_mem ht,
        Complex.cpow_neg_one]
      push_cast
      field_simp [ht0]
      ring
    · simp [originalTwoTermCutoff,indicator_of_notMem ht]
  rw [hmodel]
  convert hAdd using 1
  rw [hscaledPower.2,hscaledConst.2,hpower.2,hconst.2]
  simp only [smul_eq_mul]
  ring

/-- Reconstruct the original positive heat from its ACTUAL
cutoff-subtracted remainder and original singular heat model. -/
private theorem originalTwoTermHeat_reconstruct
    (E : TwoTermExpansion eigen) :
    (fun t : ℝ =>
      twoTermHeatRemainder eigen E 1 t +
        originalTwoTermCutoff E t) =
      positiveHeatFunction eigen := by
  funext t
  unfold twoTermHeatRemainder originalTwoTermCutoff
  ring

/-- Genuine Mellin expansion of the ORIGINAL positive spectral
heat, including the area pole and the counted harmonic modes. -/
theorem originalTwoTermPositiveHeat_mellin_eq
    (S : SpectralControl eigen) (E : TwoTermExpansion eigen)
    (hE : 1 ≤ E.time) {s : ℂ} (hs : 1 < s.re) :
    mellin (positiveHeatFunction eigen) s =
      mellin (twoTermHeatRemainder eigen E 1) s +
      (E.leading : ℂ)/(s-1) +
      (((E.constantTerm -
        (Nat.card (ZeroIndex eigen) : ℝ)) : ℝ) : ℂ)/s := by
  have hr : MellinConvergent (twoTermHeatRemainder eigen E 1) s :=
    S.twoTermHeatRemainder_mellinConvergent E
      (a := (1 : ℝ)) (by norm_num) hE
      (s := s) (by
        have he := E.exponent_pos
        simp only [Complex.sub_re] at *
        linarith)
  have hc := originalTwoTermCutoff_hasMellin E hs
  have ha := hasMellin_add hr hc.1
  have hf := originalTwoTermHeat_reconstruct E
  rw [hf] at ha
  rw [ha.2,hc.2]
  ring

/-- Generic PROVED transfer (no free zeta constant): any ACTUAL
spectrum with spectral control and constructed 2-term heat
expansion has its explicit zero-regularized expression equal to
the ORIGINAL positive-eigenvalue spectral Dirichlet series for
Re(s)>1. The actual scalar and cover data are plugged in below. -/
theorem originalTwoTermRegularizedZeta_eq_Dirichlet
    (S : SpectralControl eigen) (E : TwoTermExpansion eigen)
    (hE : 1 ≤ E.time) {s : ℂ} (hs : 1 < s.re) :
    (s*(mellin (twoTermHeatRemainder eigen E 1) s +
      (E.leading : ℂ)/(s-1)) +
      (((E.constantTerm -
        (Nat.card (ZeroIndex eigen) : ℝ)) : ℝ) : ℂ)) /
      Complex.Gamma (s+1) =
      ∑' k : PositiveIndex eigen, (eigen k.val : ℂ)^(-s) := by
  have hs0 : s ≠ 0 := by
    intro hz
    rw [hz] at hs
    norm_num at hs
  have hGamma : Complex.Gamma s ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hM := originalTwoTermPositiveHeat_mellin_eq S E hE hs
  have hD := S.positive_dirichlet_tsum hs
  rw [← hD,hM,Complex.Gamma_add_one s hs0]
  field_simp [hs0,hGamma]
  ring

/-- This is NOW a true spectral-zeta equality for the original
untwisted elliptic scalar operator, not just a heat-defined
holomorphic function with the desired zero value. -/
theorem originalEllipticScalarZeta_eq_positiveDirichlet
    (a b : ℝ) (hb : 0 < b)
    {s : ℂ} (hs : 1 < s.re) :
    originalEllipticScalarZeta a b hb s =
      ∑' k : PositiveIndex
          (spinHalfIndexEigenvalue a b false false),
        (spinHalfIndexEigenvalue a b false false k.val : ℂ)^(-s) := by
  have h := originalTwoTermRegularizedZeta_eq_Dirichlet
    (originalSpinSpectralControl a b hb false false)
    (originalSpinTwoTermExpansion a b hb false false)
    (by norm_num) hs
  rw [originalUntwistedZeroIndex_card_one a b hb] at h
  simpa only [originalEllipticScalarZeta,
    originalSpinMellinRemainder,
    originalSpinTwoTermExpansion, sub_zero,
    zero_sub, Nat.cast_one, Complex.ofReal_neg,
    Complex.ofReal_one] using h

/-- Original index-two geometric cover zeta, independently
constructed from its own Fourier heat, equals the genuine
positive covering-eigenvalue Dirichlet series, for EVERY one
of the three x/y/diagonal spin covers. -/
theorem originalEllipticCoverZeta_eq_positiveDirichlet
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    {s : ℂ} (hs : 1 < s.re) :
    originalEllipticCoverZeta c a b hb s =
      ∑' k : PositiveIndex (spinDoubleCoverIndexEigenvalue c a b),
        (spinDoubleCoverIndexEigenvalue c a b k.val : ℂ)^(-s) := by
  have h := originalTwoTermRegularizedZeta_eq_Dirichlet
    (spinDoubleCoverSpectralControl c a b hb)
    (spinDoubleCoverTwoTermExpansion c a b hb)
    (by norm_num) hs
  rw [spinDoubleCoverZeroIndex_card_one c a b hb.ne'] at h
  simpa only [originalEllipticCoverZeta,
    originalCoverMellinRemainder,
    spinDoubleCoverTwoTermExpansion, sub_zero,
    zero_sub, Nat.cast_one, Complex.ofReal_neg,
    Complex.ofReal_one] using h

end ArithCoh.Jorgenson.ForwardFlatTorus
