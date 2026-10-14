module

public import RequestProject.Jorgenson.ForwardSpinEllipticTwoStagePoissonCore
public import RequestProject.Jorgenson.ForwardSpinEllipticDualGaussianTailCore
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Exact original general-period heat two-term receiver, ten declarations.
This attaches the accepted literal dual tail to the actual raw heat trace
through two Poisson transforms, retaining b/(4*pi*t), zero constant, and
K(a,b)*t. No caller-supplied decay, Mellin value or determinant is assumed.
UNCOMPILED source proposal; proof-only normalization is recorded separately. -/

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
  exact mul_nonneg (by positivity)
    (originalSpinDualGaussianConstant_nonneg a b)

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
        dsimp [g]
        split_ifs
        · exact le_rfl
        · exact (Real.exp_pos _).le)
      (fun p => by
        dsimp [g]
        split_ifs
        · exact (Real.exp_pos _).le
        · exact le_rfl)
      hG
  have hnorm_eq (p : ℤ × ℤ) : ‖f p‖ = g p := by
    dsimp [f,g]
    split_ifs with hp
    · simp
    · exact originalSpinPoissonDualKernel_norm a b t ε δ p.1 p.2
  have hnorm : Summable (fun p : ℤ × ℤ => ‖f p‖) :=
    hg.congr (fun p => (hnorm_eq p).symm)
  have hsum := norm_tsum_le_tsum_norm hnorm
  have htail :
      (∑' p : ℤ × ℤ, g p) = originalSpinDualHeatTail a b t := by
    unfold originalSpinDualHeatTail
    have hzero : (finTwoArrowEquiv ℤ).symm (0,0) =
        (0 : Fin 2 → ℤ) := by
      funext i
      fin_cases i <;> rfl
    have hz (p : ℤ × ℤ) :
        (finTwoArrowEquiv ℤ).symm p = (0 : Fin 2 → ℤ) ↔
          p = (0,0) := by
      rw [← hzero]
      exact (finTwoArrowEquiv ℤ).symm.injective.eq_iff
    calc
      (∑' p : ℤ × ℤ, g p) =
          ∑' p : ℤ × ℤ,
            if (finTwoArrowEquiv ℤ).symm p = 0 then 0
            else originalSpinDualGaussian a b t
              ((finTwoArrowEquiv ℤ).symm p) := by
        apply tsum_congr
        intro p
        simp only [hz p] <;> rfl
      _ = _ := (finTwoArrowEquiv ℤ).symm.tsum_eq
        (fun k : Fin 2 → ℤ =>
          if k = 0 then (0 : ℝ) else originalSpinDualGaussian a b t k)
  rw [show (∑' p : ℤ × ℤ, ‖f p‖) = ∑' p : ℤ × ℤ, g p from
    tsum_congr hnorm_eq,htail] at hsum
  exact hsum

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
    rw [hPoisson,hDecomp] <;> rfl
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
    rw [← Real.norm_eq_abs,← Complex.norm_real,hident,norm_mul,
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
  have hexponent :
      -Real.pi*(originalSpinDualCoercivity a b/(8*Real.pi)) =
        -originalSpinDualCoercivity a b/8 := by
    field_simp [Real.pi_ne_zero] <;> ring
  simpa only [originalSpinDualGaussianConstant,hexponent] using h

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
      rw [neg_div,Real.exp_neg,one_div]
    _ ≤ 1/((c/(8*t))^2/2) :=
      one_div_le_one_div_of_le (by positivity) hquad
    _ = 128*t^2/c^2 := by
      field_simp [hc.ne',ht.ne'] <;> ring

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
      _ ≤ _ := by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right he hC) hArea
  have heq :
      (b/(4*Real.pi*t))*(128*t^2/c^2)*C =
      originalSpinHeatErrorConstant a b * t := by
    unfold originalSpinHeatErrorConstant
    dsimp [c,C]
    field_simp [ht.ne',hc.ne',Real.pi_ne_zero] <;> ring
  simpa only [sub_zero,div_div] using hstep.trans_eq heq

end ArithCoh.Jorgenson.ForwardFlatTorus
