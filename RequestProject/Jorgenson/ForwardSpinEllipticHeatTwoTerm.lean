module

public import RequestProject.Jorgenson.ForwardSpinEllipticTwoStagePoisson
public import RequestProject.Jorgenson.ForwardHeatZetaInterface
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Actual elliptic spin heat expansion: leading area term, ZERO constant

For arbitrary τ=a+i*b, b>0, and any original half-spin character,
the *actual* Fourier heat trace has, by two genuine Poisson sums,

  H(t)=b/(4*pi*t) * (1 + R_spin(t)),

where R_spin is the nonzero-direct-dual-lattice sum carrying the
original Z/2 holonomies. Its norm is bounded by the genuine positive
dual Gaussian tail constructed independently from the original metric.

With c=b²/(2*b²+1+2*a²), the punctured dual Gaussian satisfies
  0<=Tail(t)<=C*exp(-c/(8*t)), 0<t<=1.
Using e^-x<=2/x² (x>0), the trace therefore obeys
  |H(t) - b/(4*pi*t)| <= K(a,b)*t.

In particular the ORIGINAL spin heat coefficient of t^0 is
EXACTLY ZERO, not supplied by a record field. The nontrivial spin
sector has no harmonic zero mode from the prior actual spectral gap.

This supplies the correct local analytic input for the twisted
Mellin/zeta continuation. It does not supply its determinant special
value or Quillen/Faltings normalization.

NO Lean compilation, CI, or new branch; uncompiled source candidate.
-/

@[expose] public noncomputable section

open Complex Set
open ArithCoh.Jorgenson.ForwardHeatZeta
open ArithCoh.Jorgenson.ForwardThetaGaussian
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

def originalSpinDualGaussianConstant (a b : ℝ) : ℝ :=
  (2 / (1 - Real.exp (-originalSpinDualCoercivity a b / 8))) ^ 2

def originalSpinHeatErrorConstant (a b : ℝ) : ℝ :=
  (32 * b / (Real.pi * (originalSpinDualCoercivity a b) ^ 2)) *
    originalSpinDualGaussianConstant a b

theorem originalSpinDualGaussianConstant_nonneg (a b : ℝ) :
    0 ≤ originalSpinDualGaussianConstant a b := by
  unfold originalSpinDualGaussianConstant
  positivity

theorem originalSpinHeatErrorConstant_nonneg
    (a b : ℝ) (hb : 0 < b) :
    0 ≤ originalSpinHeatErrorConstant a b := by
  unfold originalSpinHeatErrorConstant
  exact mul_nonneg (by positivity) (originalSpinDualGaussianConstant_nonneg a b)

/-- The original unphased dual kernel takes value 1 at the
lattice origin; all other terms are the true small-time correction. -/
theorem originalSpinPoissonDualKernel_origin
    (a b t : ℝ) (ε δ : Bool) :
    originalSpinPoissonDualKernel a b t ε δ 0 0 = 1 := by
  simp [originalSpinPoissonDualKernel,
    originalSpinDualGaussian,originalSpinDualQuadratic]

/-- The actual complex characteristic correction is bounded in norm
by the independently constructed positive REAL dual Gaussian tail.
No hypothesis on the sign of the theta-characteristic is needed. -/
theorem originalSpinPoissonDualCorrection_norm_le_tail
    (a b t : ℝ) (hb : 0 < b) (ht : 0 < t)
    (ε δ : Bool) :
    ‖(∑' p : ℤ × ℤ,
      if p = (0,0) then (0 : ℂ)
      else originalSpinPoissonDualKernel a b t ε δ p.1 p.2)‖ ≤
      originalSpinDualHeatTail a b t := by
  let f : ℤ × ℤ → ℂ := fun p =>
    if p = (0,0) then 0
    else originalSpinPoissonDualKernel a b t ε δ p.1 p.2
  let g : ℤ × ℤ → ℝ := fun p =>
    if p = (0,0) then 0
    else originalSpinDualGaussian a b t (![p.1,p.2])
  have hG : Summable (fun p : ℤ × ℤ =>
      originalSpinDualGaussian a b t (![p.1,p.2])) := by
    exact (originalSpinDualGaussian_summable a b t hb ht).comp_injective
      ((finTwoArrowEquiv ℤ).symm.injective)
  have hg : Summable g := by
    apply Summable.of_nonneg_of_le
      (fun p => by
        dsimp [g]; split_ifs
        · exact le_rfl
        · exact (Real.exp_pos _).le)
      (fun p => by
        dsimp [g]; split_ifs
        · exact (Real.exp_pos _).le
        · exact le_rfl)
      hG
  have hfg : ∀ p, ‖f p‖ = g p := by
    intro p
    dsimp [f,g]
    split_ifs with hp
    · simp
    · exact originalSpinPoissonDualKernel_norm a b t ε δ p.1 p.2
  have hnorm : Summable (fun p : ℤ × ℤ => ‖f p‖) := by
    simpa only [hfg] using hg
  have hsum := norm_tsum_le_tsum_norm hnorm
  have htail :
      (∑' p : ℤ × ℤ, g p) = originalSpinDualHeatTail a b t := by
    unfold originalSpinDualHeatTail
    rw [← (finTwoArrowEquiv ℤ).tsum_eq]
    apply tsum_congr
    intro c
    have hc : ![c 0, c 1] = c := by
      ext i; fin_cases i <;> rfl
    have hiff : ((c 0, c 1) = ((0 : ℤ), (0 : ℤ))) ↔ c = 0 := by
      constructor
      · intro h
        rw [Prod.mk.injEq] at h
        ext i; fin_cases i
        · exact h.1
        · exact h.2
      · rintro rfl; rfl
    change (if (c 0, c 1) = ((0 : ℤ), (0 : ℤ)) then (0 : ℝ)
      else originalSpinDualGaussian a b t ![c 0, c 1]) = _
    rw [hc]
    by_cases h0 : c = 0
    · rw [if_pos (hiff.mpr h0), if_pos h0]
    · rw [if_neg (fun h => h0 (hiff.mp h)), if_neg h0]
  calc _ ≤ _ := hsum
    _ = ∑' p : ℤ × ℤ, g p := tsum_congr hfg
    _ = _ := htail

/-- EXACT original spin heat trace remainder is bounded by the
true nonzero direct-lattice Gaussian, with the right b/(4*pi*t)
area coefficient. -/
theorem spinHalfHeat_remainder_le_dualTail
    (a b t : ℝ) (hb : 0 < b) (ht : 0 < t)
    (ε δ : Bool) :
    |spinHalfFourierHeat a b ε δ t - b/(4*Real.pi*t)| ≤
      (b/(4*Real.pi*t)) * originalSpinDualHeatTail a b t := by
  have hPoisson := spinHalfFourierHeat_twoStagePoisson
    a b t hb ht ε δ
  have hSummable := originalSpinPoissonDualKernel_summable
    a b t hb ht ε δ
  have hDecomp := hSummable.tsum_eq_add_tsum_ite ((0,0) : ℤ × ℤ)
  rw [originalSpinPoissonDualKernel_origin] at hDecomp
  let T : ℂ := ∑' p : ℤ × ℤ,
    if p = (0,0) then 0
    else originalSpinPoissonDualKernel a b t ε δ p.1 p.2
  have hPoisson' :
      ((spinHalfFourierHeat a b ε δ t : ℝ) : ℂ) =
        ((b/(4*Real.pi*t) : ℝ) : ℂ) * (1+T) := by
    rw [hPoisson,hDecomp]
  have hArea : 0 ≤ b/(4*Real.pi*t) := by positivity
  have hbound := originalSpinPoissonDualCorrection_norm_le_tail
    a b t hb ht ε δ
  have hident :
      (((spinHalfFourierHeat a b ε δ t -
        b/(4*Real.pi*t) : ℝ) : ℂ)) =
      ((b/(4*Real.pi*t) : ℝ) : ℂ) * T := by
    rw [Complex.ofReal_sub,hPoisson']
    ring
  have hnorm :
      |spinHalfFourierHeat a b ε δ t - b/(4*Real.pi*t)| =
        (b/(4*Real.pi*t)) * ‖T‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real,hident,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg hArea]
  rw [hnorm]
  exact mul_le_mul_of_nonneg_left hbound hArea

/-- The actual fixed-time dual Gaussian is bounded by the explicit
uniform translated-Gaussian constant of the SAME original metric. -/
theorem originalSpinDualGaussian_fixedBound
    (a b : ℝ) (hb : 0 < b) :
    (∑' p : Fin 2 → ℤ,
      finiteLatticeGaussian 2 (fun _ => 0)
        (originalSpinDualCoercivity a b / (8*Real.pi)) p) ≤
      originalSpinDualGaussianConstant a b := by
  have hc := originalSpinDualCoercivity_pos a b hb
  have hs : 0 < originalSpinDualCoercivity a b / (8*Real.pi) := by
    positivity
  have h := finiteLatticeGaussian_tsum_uniform 2 (fun _ => 0)
    (originalSpinDualCoercivity a b/(8*Real.pi)) hs
  unfold originalSpinDualGaussianConstant
  convert h using 1
  congr 3
  field_simp [Real.pi_ne_zero]

/-- Explicit elementary Gaussian small-time inequality from the
actual exponential power bound, not a free 'small error' axiom. -/
theorem originalSpinExponential_le_quadratic
    (c t : ℝ) (hc : 0 < c) (ht : 0 < t) :
    Real.exp (-c/(8*t)) ≤ 128 * t^2 / c^2 := by
  have hx : 0 < c/(8*t) := by positivity
  have hquad := Real.pow_div_factorial_le_exp
    (c/(8*t)) hx.le 2
  norm_num at hquad
  calc
    Real.exp (-c/(8*t)) = 1/Real.exp (c/(8*t)) := by
      rw [neg_div, Real.exp_neg, one_div]
    _ ≤ 1/((c/(8*t))^2/2) :=
      one_div_le_one_div_of_le (by positivity) hquad
    _ = 128*t^2/c^2 := by
      field_simp [hc.ne',ht.ne']
      ring

/-- The TRUE spin heat trace has a first term b/(4*pi*t),
NO constant term, and O(t) remainder. Both the real tau coupling
and the half-spin character are retained by the Poisson proof. -/
theorem spinHalfFourierHeat_twoTerm
    (a b t : ℝ) (hb : 0 < b) (ht : 0 < t)
    (ht1 : t ≤ 1) (ε δ : Bool) :
    |spinHalfFourierHeat a b ε δ t -
      (b/(4*Real.pi))/t - 0| ≤
        originalSpinHeatErrorConstant a b * t := by
  let c := originalSpinDualCoercivity a b
  let C := originalSpinDualGaussianConstant a b
  have hc : 0 < c := originalSpinDualCoercivity_pos a b hb
  have hC : 0 ≤ C := originalSpinDualGaussianConstant_nonneg a b
  have htail := originalSpinDualHeatTail_exponential_bound
    a b t hb ht ht1
  have hfix := originalSpinDualGaussian_fixedBound a b hb
  have hr := spinHalfHeat_remainder_le_dualTail
    a b t hb ht ε δ
  have he := originalSpinExponential_le_quadratic c t hc ht
  have hArea : 0 ≤ b/(4*Real.pi*t) := by positivity
  have hgauss : 0 ≤ Real.exp (-c/(8*t)) := (Real.exp_pos _).le
  have htail' :
      originalSpinDualHeatTail a b t ≤
        Real.exp (-c/(8*t))*C := by
    exact htail.trans (mul_le_mul_of_nonneg_left hfix hgauss)
  have hstep :
      |spinHalfFourierHeat a b ε δ t - b/(4*Real.pi*t)| ≤
        (b/(4*Real.pi*t)) *
          (128*t^2/c^2) * C := by
    calc
      _ ≤ (b/(4*Real.pi*t)) * originalSpinDualHeatTail a b t := hr
      _ ≤ (b/(4*Real.pi*t)) * (Real.exp (-c/(8*t))*C) :=
        mul_le_mul_of_nonneg_left htail' hArea
      _ ≤ (b/(4*Real.pi*t)) * ((128*t^2/c^2) * C) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hC) hArea
      _ = _ := (mul_assoc _ _ _).symm
  have heq :
      (b/(4*Real.pi*t))*(128*t^2/c^2)*C =
      originalSpinHeatErrorConstant a b * t := by
    unfold originalSpinHeatErrorConstant
    dsimp [c,C]
    field_simp [ht.ne',hc.ne',Real.pi_ne_zero]
    ring
  simpa only [sub_zero,div_div] using hstep.trans_eq heq

/-- Export the actual twisted two-term expansion as a fully
CONSTRUCTED spectral interface. Its fields are all supplied
by the original half-spin Fourier + two-Poisson proof chain,
not by a caller's assumed heat remainder or constant. -/
def originalSpinTwoTermExpansion (a b : ℝ) (hb : 0 < b)
    (ε δ : Bool) :
    TwoTermExpansion (spinHalfIndexEigenvalue a b ε δ) where
  leading := b/(4*Real.pi)
  constantTerm := 0
  exponent := 1
  exponent_pos := zero_lt_one
  time := 1
  time_pos := zero_lt_one
  errorConstant := originalSpinHeatErrorConstant a b
  errorConstant_nonneg := originalSpinHeatErrorConstant_nonneg a b hb
  remainder := fun t ht ht1 => by
    change |spinHalfFourierHeat a b ε δ t -
      (b/(4*Real.pi))/t - 0| ≤
        originalSpinHeatErrorConstant a b * t ^ (1 : ℝ)
    simpa only [Real.rpow_one] using
      spinHalfFourierHeat_twoTerm a b t hb ht ht1 ε δ

end ArithCoh.Jorgenson.ForwardFlatTorus
