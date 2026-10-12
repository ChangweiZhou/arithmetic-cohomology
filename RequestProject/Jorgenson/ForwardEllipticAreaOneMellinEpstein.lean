module

public import RequestProject.Jorgenson.ForwardEllipticOriginalEpsteinSpectralIndex
public import RequestProject.Jorgenson.ForwardEllipticAreaOneThetaMellin
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# TRUE arbitrary-tau completed-theta Mellin / scalar spectral zeta / Epstein bridge

Let b=Im tau>0, Q(m,n)=(n-a*m)^2+(b*m)^2, and use the ORIGINAL
positive Fourier scalar spectrum lambda=(4*pi²/b²)Q.

The previously constructed theta is AREA ONE:
  Theta(x)=sum_(m,n) exp(-pi*x*Q(m,n)/b).
It is related to the RAW Euclidean scalar positive heat trace by
  positiveHeat_raw(t) = Theta(4*pi*t/b)-1.

Consequently, for every COMPLEX s with Re(s)>1,
  Z_raw(s)= (4*pi/b)^(-s)*Lambda_theta(s)/Gamma(s).

This module proves that identity for the independently constructed
heat-Mellin scalar zeta, using the real original heat and Mathlib's
actual Mellin scaling theorem. Combining the independent real
Epstein spectral index producer with complex-power multiplication
then proves on the original REAL domain s>1,

  Lambda_theta(s)=(pi/b)^(-s)*Gamma(s)*E_tau(s).

The factor (pi/b)^(-s), rather than pi^(-s), is essential: the
theta was normalized to area one. Neither side is DEFINED by this
identity. This is a new uncompiled Lean proof source; no Lean/Lake/CI.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory
open scoped BigOperators Topology

namespace ArithCoh.Jorgenson.ForwardElliptic

open ArithCoh.Jorgenson.ForwardFlatTorus
open ArithCoh.Jorgenson.ForwardHeatZeta

/-- The ACTUAL positive geometric Fourier heat has precisely the
original area-one theta with temperature factor 4*pi/b. -/
theorem originalScalarPositiveHeat_eq_areaTheta
    (a b t : ℝ) (hb : 0 < b) (ht : 0 < t) :
    positiveHeatFunction (spinHalfIndexEigenvalue a b false false) t =
      originalAreaOneEpsteinThetaComplex a b (4*Real.pi*t/b) - 1 := by
  let S := originalSpinSpectralControl a b hb false false
  have htime : 0 < 4*Real.pi*t/b := by positivity
  have hscale : b*(4*Real.pi*t/b)/(4*Real.pi)=t := by
    field_simp [hb.ne',Real.pi_ne_zero]
    ring
  have htheta := originalAreaOneEpsteinTheta_sub_one_eq_positiveHeat
    a b (4*Real.pi*t/b) hb htime
  rw [hscale] at htheta
  have hheat := S.positiveHeatFunction_eq ht
  calc
    positiveHeatFunction (spinHalfIndexEigenvalue a b false false) t =
        ((∑' k : PositiveIndex
          (spinHalfIndexEigenvalue a b false false),
          Real.exp (-t*
            spinHalfIndexEigenvalue a b false false k.val)) : ℝ) :=
      hheat
    _ = originalAreaOneEpsteinThetaComplex a b (4*Real.pi*t/b)-1 := by
      rw [← htheta]
      simp [originalAreaOneEpsteinThetaComplex]

/-- Genuine Mellin scaling, with the exact positive time dilation:
the ORIGINAL RAW Euclidean heat uses t; the normalized theta uses
u=(4*pi/b)*t. Their Mellin factors are NOT interchangeable. -/
theorem originalScalarPositiveHeat_mellin_eq_completed
    (a b : ℝ) (hb : 0 < b) {s : ℂ} (hs : 1 < s.re) :
    mellin (positiveHeatFunction
      (spinHalfIndexEigenvalue a b false false)) s =
      (((4*Real.pi/b : ℝ) : ℂ)^(-s)) *
        originalAreaOneCompletedMellin a b hb s := by
  let α : ℝ := 4*Real.pi/b
  have hα : 0 < α := by dsimp [α]; positivity
  have heq :
      mellin (positiveHeatFunction
        (spinHalfIndexEigenvalue a b false false)) s =
        mellin (fun t : ℝ =>
          (fun u : ℝ => originalAreaOneEpsteinThetaComplex a b u-1) (α*t)) s := by
    unfold mellin
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simpa [α, mul_div_assoc] using
      originalScalarPositiveHeat_eq_areaTheta a b t hb ht
  rw [heq, mellin_comp_mul_left
    (fun u : ℝ => originalAreaOneEpsteinThetaComplex a b u - 1)
    s (a := α) hα,
    (originalAreaOneCompletedMellin_hasMellin a b hb hs).2]
  simp only [α, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat, smul_eq_mul]

/-- The constructed scalar regularization is identified with
the positive RAW spectral Mellin on the ACTUAL domain Re(s)>1.
This consumes independently proved Dirichlet agreements on
both sides, not a prescribed zeta value. -/
theorem originalScalarZeta_eq_positiveHeatMellin
    (a b : ℝ) (hb : 0 < b) {s : ℂ} (hs : 1 < s.re) :
    originalEllipticScalarZeta a b hb s =
      mellin (positiveHeatFunction
        (spinHalfIndexEigenvalue a b false false)) s /
          Complex.Gamma s := by
  have hz := originalEllipticScalarZeta_eq_positiveDirichlet a b hb hs
  have hd := (originalSpinSpectralControl a b hb false false).
    positive_dirichlet_tsum hs
  exact hz.trans hd.symm

/-- Spectral zeta / completed theta Mellin equality on the
ENTIRE complex convergence half-plane. Both objects are obtained
from their ORIGINAL, independent Fourier-heat definitions. -/
theorem originalScalarZeta_eq_areaOneCompleted
    (a b : ℝ) (hb : 0 < b) {s : ℂ} (hs : 1 < s.re) :
    originalEllipticScalarZeta a b hb s =
      (((4*Real.pi/b : ℝ) : ℂ)^(-s)) *
        originalAreaOneCompletedMellin a b hb s /
          Complex.Gamma s := by
  rw [originalScalarZeta_eq_positiveHeatMellin a b hb hs,
    originalScalarPositiveHeat_mellin_eq_completed a b hb hs]

/-- The EXACT factorization of the raw Euclidean Fourier eigenvalue:
  4*pi²/b² = (4*pi/b)*(pi/b).
Complex powers can split because both factors are POSITIVE REAL,
not because complex exponentiation is multiplicative in general. -/
theorem originalRawEigenvalueScale_cpow_factor
    (b : ℝ) (hb : 0 < b) (s : ℂ) :
    (((4*Real.pi^2/b^2 : ℝ) : ℂ)^(-s)) =
      (((4*Real.pi/b : ℝ) : ℂ)^(-s)) *
      (((Real.pi/b : ℝ) : ℂ)^(-s)) := by
  have hbase : 4*Real.pi^2/b^2 =
      (4*Real.pi/b)*(Real.pi/b) := by
    field_simp [hb.ne']
    ring
  have ha : 0 ≤ 4*Real.pi/b := by positivity
  have hc : 0 ≤ Real.pi/b := by positivity
  rw [hbase]
  exact Complex.mul_cpow_ofReal_nonneg ha hc (-s)

/-- Genuine completed theta Mellin / original Epstein spectral
Dirichlet equality on real s>1. No Epstein/eta special value
is installed on either side or in a record. -/
theorem originalAreaOneCompletedMellin_eq_Epstein_real
    (a b s : ℝ) (hb : 0 < b) (hs : 1 < s) :
    originalAreaOneCompletedMellin a b hb (s : ℂ) =
      (((Real.pi/b : ℝ) : ℂ)^(-(s : ℂ))) *
        Complex.Gamma (s : ℂ) *
          (originalGeneralEpsteinSeries a b s : ℂ) := by
  let A : ℂ := (((4*Real.pi/b : ℝ) : ℂ)^(-(s : ℂ)))
  let P : ℂ := (((Real.pi/b : ℝ) : ℂ)^(-(s : ℂ)))
  let Γ : ℂ := Complex.Gamma (s : ℂ)
  let E : ℂ := (originalGeneralEpsteinSeries a b s : ℂ)
  let Λ : ℂ := originalAreaOneCompletedMellin a b hb (s : ℂ)
  have hs0 : 1 < (s : ℂ).re := by simpa using hs
  have hΓ : Γ ≠ 0 := by
    dsimp [Γ]
    exact Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hA0 : (((4*Real.pi/b : ℝ) : ℂ)) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hA : A ≠ 0 :=
    (Complex.cpow_ne_zero_iff).mpr (Or.inl hA0)
  have hM : A*Λ/Γ =
      (A*P)*E := by
    calc
      A*Λ/Γ = originalEllipticScalarZeta a b hb (s : ℂ) :=
        (originalScalarZeta_eq_areaOneCompleted a b hb hs0).symm
      _ = (((4*Real.pi^2/b^2 : ℝ) : ℂ)^(-(s : ℂ)))*E :=
        originalEllipticScalarZeta_eq_originalEpstein_real a b s hb hs
      _ = (A*P)*E := by
        rw [originalRawEigenvalueScale_cpow_factor b hb (s : ℂ)]
  have hcancel : A*Λ = A*(P*Γ*E) := by
    calc
      A*Λ = (A*Λ/Γ)*Γ := by rw [div_mul_cancel₀ _ hΓ]
      _ = ((A*P)*E)*Γ := congrArg (fun x : ℂ => x*Γ) hM
      _ = A*(P*Γ*E) := by ring
  exact mul_left_cancel₀ hA hcancel

end ArithCoh.Jorgenson.ForwardElliptic
