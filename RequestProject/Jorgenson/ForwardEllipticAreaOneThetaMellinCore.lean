module

public import RequestProject.Jorgenson.ForwardEllipticAreaOneThetaPoissonCore
public import RequestProject.Jorgenson.ForwardSpinEllipticSpectralControlCore
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Constructed arbitrary-period auxiliary theta Mellin FE

The historical area-one names denote the auxiliary analytic series,
with raw heat time b*t/(4*pi), not a constructed physical area-one operator.
The completed Lambda is meromorphic; Lambda-zero is its entire regular part.

For EVERY tau=a+i*b, b>0, the preceding module derived the ORIGINAL
positive Fourier theta reciprocal equation

  Theta_tau(t) = t^(-1) Theta_tau(1/t),

using two genuine Gaussian Poisson transformations and integral
dual-lattice rotation. Here we supply its remaining analytic
producer fields, rather than postulate them:
  * continuity for t>0, from the original torus spectral heat sum;
  * exponential decay of Theta_tau(t)-1, from the genuine positive
    spectral gap and original heat summability;
  * rapid decay by Mathlib's exp-vs-real-power theorem.

This populates the existing general WeakFEPair object, with
  f=g=Theta_tau, k=1, epsilon=1, f0=g0=1,
and therefore constructs its entire theta Mellin regular part and
functional equation, without an invented Epstein special value.

The next original-object producer must identify the Mellin function
with the genuine original general-period Epstein Dirichlet series
and calculate its finite part using the independently constructed
shifted cotangent/eta product rows. That eta VALUE is not assumed.

No Lean compilation, CI, or new branch. Source-level candidate.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped Topology BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

open ArithCoh.Jorgenson.ForwardHeatZeta
open ArithCoh.Jorgenson.ForwardThetaGaussian

def originalAreaOneEpsteinThetaComplex (a b t : ℝ) : ℂ :=
  (originalAreaOneEpsteinTheta a b t : ℂ)

/-- The literal scalar theta from the original closed-torus Fourier
spectrum is continuous at all positive temperatures. -/
theorem originalAreaOneEpsteinTheta_continuousOn
    (a b : ℝ) (hb : 0 < b) :
    ContinuousOn (originalAreaOneEpsteinTheta a b) (Ioi 0) := by
  let S := originalSpinSpectralControl a b hb false false
  have hH : ContinuousOn
      (fun t : ℝ => spinHalfFourierHeat a b false false t)
      (Ioi 0) := by
    simpa only [spinHalfFourierHeat,spectralTrace,
      spinHalfIndexEigenvalue] using S.trace_continuousOn
  have htime : Continuous
      (fun t : ℝ => b*t/(4*Real.pi)) := by fun_prop
  have hmap : MapsTo (fun t : ℝ => b*t/(4*Real.pi))
      (Ioi 0) (Ioi 0) := by
    intro t ht
    exact div_pos (mul_pos hb ht)
      (mul_pos (by norm_num) Real.pi_pos)
  have hcomp := hH.comp htime.continuousOn hmap
  have heq :
      originalAreaOneEpsteinTheta a b =
        (fun t : ℝ =>
          spinHalfFourierHeat a b false false
            (b*t/(4*Real.pi))) := by
    funext t
    exact originalAreaOneEpsteinTheta_eq_scalarHeat a b t hb
  rwa [heq]

theorem originalAreaOneEpsteinThetaComplex_continuousOn
    (a b : ℝ) (hb : 0 < b) :
    ContinuousOn (originalAreaOneEpsteinThetaComplex a b) (Ioi 0) :=
  Complex.continuous_ofReal.comp_continuousOn
    (originalAreaOneEpsteinTheta_continuousOn a b hb)

/-- The original theta minus exactly ONE harmonic zero frequency
is the genuine positive spectral heat sum, at time b*t/(4*pi). -/
theorem originalAreaOneEpsteinTheta_sub_one_eq_positiveHeat
    (a b t : ℝ) (hb : 0 < b) (ht : 0 < t) :
    originalAreaOneEpsteinTheta a b t - 1 =
      ∑' k : PositiveIndex (spinHalfIndexEigenvalue a b false false),
        Real.exp (-(b*t/(4*Real.pi))*
          spinHalfIndexEigenvalue a b false false k.val) := by
  let S := originalSpinSpectralControl a b hb false false
  have htime : 0 < b*t/(4*Real.pi) := by positivity
  have h := S.trace_eq_zeroModes_add_positive htime
  have hcard := originalUntwistedZeroIndex_card_one a b hb
  rw [hcard] at h
  simp only [Nat.cast_one] at h
  rw [originalAreaOneEpsteinTheta_eq_scalarHeat a b t hb]
  change spinHalfFourierHeat a b false false
    (b*t/(4*Real.pi))-1 = _
  change spinHalfFourierHeat a b false false
    (b*t/(4*Real.pi)) =
      1+∑' k : PositiveIndex (spinHalfIndexEigenvalue a b false false),
        Real.exp (-(b*t/(4*Real.pi))*
          spinHalfIndexEigenvalue a b false false k.val) at h
  linarith

/-- The true nonzero-mode part is nonnegative, since every
original Fourier heat eigenvalue is a positive exponential. -/
theorem originalAreaOneEpsteinTheta_ge_one
    (a b t : ℝ) (hb : 0 < b) (ht : 0 < t) :
    1 ≤ originalAreaOneEpsteinTheta a b t := by
  rw [← sub_nonneg,originalAreaOneEpsteinTheta_sub_one_eq_positiveHeat
    a b t hb ht]
  exact tsum_nonneg (fun _ => (Real.exp_pos _).le)

/-- Exponential decay of the TRUE arbitrary-period theta tail at
large t. The constant and positive exponent come from a true
positive eigenvalue gap, not a free asymptotic hypothesis. -/
theorem originalAreaOneEpsteinTheta_exp_decay
    (a b : ℝ) (hb : 0 < b) :
    ∃ «λ» > 0, (fun t : ℝ =>
        originalAreaOneEpsteinThetaComplex a b t - 1) =O[atTop]
      (fun t : ℝ => Real.exp (-«λ»*t)) := by
  let S := originalSpinSpectralControl a b hb false false
  obtain ⟨gap,hgap,hmode⟩ := S.exists_positive_gap
  let c : ℝ := b/(4*Real.pi)
  have hc : 0 < c := by dsimp [c]; positivity
  let «λ» : ℝ := c*gap
  have «hλ» : 0 < «λ» := mul_pos hc hgap
  let Q : ℝ := ∑' k :
    PositiveIndex (spinHalfIndexEigenvalue a b false false),
      Real.exp (-c*spinHalfIndexEigenvalue a b false false k.val)
  have hQ : 0 ≤ Q := tsum_nonneg (fun _ => (Real.exp_pos _).le)
  refine ⟨«λ»,«hλ»,isBigO_iff.mpr
    ⟨(Real.exp «λ»)*Q,?_⟩⟩
  filter_upwards [eventually_ge_atTop 1] with t ht
  have htt : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hct : c ≤ c*t :=
    (le_mul_iff_one_le_right hc).mpr ht
  have hbound := S.positive_heat_decay hmode hc hct
  have htail :
      originalAreaOneEpsteinTheta a b t - 1 ≤
        Real.exp (-(c*t-c)*gap)*Q := by
    rw [originalAreaOneEpsteinTheta_sub_one_eq_positiveHeat
      a b t hb htt]
    have htime : c*t = b*t/(4*Real.pi) := by
      dsimp [c]
      ring
    rw [← htime]
    exact hbound
  have hnonneg :=
    sub_nonneg.mpr (originalAreaOneEpsteinTheta_ge_one a b t hb htt)
  change
    ‖(originalAreaOneEpsteinTheta a b t : ℂ) - (1 : ℝ)‖ ≤
      ((Real.exp «λ»)*Q)* ‖Real.exp (-«λ»*t)‖
  rw [← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg hnonneg,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    _ ≤ Real.exp (-(c*t-c)*gap)*Q := htail
    _ = (Real.exp «λ»*Q)*Real.exp (-«λ»*t) := by
      rw [show -(c*t-c)*gap = «λ» + (-«λ»*t) by
        dsimp [«λ»]; ring,
        Real.exp_add]
      ring

/-- Any real power loses to the genuine elliptic Gaussian tail.
This is the rapid decay requirement for Mathlib's FE framework. -/
theorem originalAreaOneEpsteinTheta_rapid_decay
    (a b : ℝ) (hb : 0 < b) (r : ℝ) :
    (fun t : ℝ => originalAreaOneEpsteinThetaComplex a b t - 1)
      =O[atTop] (fun t : ℝ => t ^ r) := by
  obtain ⟨«λ»,«hλ»,htop⟩ :=
    originalAreaOneEpsteinTheta_exp_decay a b hb
  exact htop.trans
    (_root_.isLittleO_exp_neg_mul_rpow_atTop «hλ» r).isBigO

/-- Genuine ORIGINAL non-square elliptic theta reciprocal FE,
on the auxiliary analytic index lattice. -/
theorem originalAreaOneEpsteinThetaComplex_reciprocal
    (a b t : ℝ) (hb : 0 < b) (ht : 0 < t) :
    originalAreaOneEpsteinThetaComplex a b (1/t) =
      (t : ℂ)*originalAreaOneEpsteinThetaComplex a b t := by
  have h := originalAreaOneEpsteinTheta_reciprocal a b t hb ht
  have htne : t ≠ 0 := ht.ne'
  have hr : originalAreaOneEpsteinTheta a b (1/t) =
      t*originalAreaOneEpsteinTheta a b t := by
    apply (inv_mul_eq_iff_eq_mul₀ htne).mp
    simpa only [one_div] using h.symm
  change (originalAreaOneEpsteinTheta a b (1/t) : ℂ) =
    (t : ℂ) * (originalAreaOneEpsteinTheta a b t : ℂ)
  exact_mod_cast hr

/-- Fully constructed auxiliary analytic arbitrary-τ theta FE data.
No functional equation, heat constant or decay bound is
supplied by a caller; all fields refer to actual producers. -/
def originalAreaOneThetaFEPair
    (a b : ℝ) (hb : 0 < b) : WeakFEPair ℂ where
  f := originalAreaOneEpsteinThetaComplex a b
  g := originalAreaOneEpsteinThetaComplex a b
  k := 1
  ε := 1
  f₀ := 1
  g₀ := 1
  hf_int := (originalAreaOneEpsteinThetaComplex_continuousOn a b hb).locallyIntegrableOn
    measurableSet_Ioi
  hg_int := (originalAreaOneEpsteinThetaComplex_continuousOn a b hb).locallyIntegrableOn
    measurableSet_Ioi
  hk := zero_lt_one
  hε := one_ne_zero
  h_feq := by
    intro t ht
    simpa only [Real.rpow_one, one_mul, smul_eq_mul] using
      originalAreaOneEpsteinThetaComplex_reciprocal a b t hb ht
  hf_top := originalAreaOneEpsteinTheta_rapid_decay a b hb
  hg_top := originalAreaOneEpsteinTheta_rapid_decay a b hb

/-- Its completed Mellin function is the ACTUAL meromorphic FE
construction supplied by Mathlib, specialized to the original
elliptic theta from the constructed Fourier spectrum.
The separate Lambda-zero definition below is its entire regular part. -/
def originalAreaOneCompletedMellin (a b : ℝ) (hb : 0 < b) :
    ℂ → ℂ :=
  (originalAreaOneThetaFEPair a b hb).Λ

def originalAreaOneCompletedMellin₀ (a b : ℝ) (hb : 0 < b) :
    ℂ → ℂ :=
  (originalAreaOneThetaFEPair a b hb).Λ₀

theorem originalAreaOneCompletedMellin_hasMellin
    (a b : ℝ) (hb : 0 < b) {s : ℂ} (hs : 1 < s.re) :
    HasMellin
      (fun t : ℝ => originalAreaOneEpsteinThetaComplex a b t - 1)
      s (originalAreaOneCompletedMellin a b hb s) :=
  (originalAreaOneThetaFEPair a b hb).hasMellin hs

end ArithCoh.Jorgenson.ForwardFlatTorus
