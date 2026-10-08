import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Set

namespace ArithCoh.Parshin.HodgePatch

def c3Equation (x y : ℂ) : ℂ :=
  8*y^4-y^3-18*x*y^2-(x^3+2*x+3)*y-(x^2+1)^2

def c3Fy (x y : ℂ) : ℂ := 32*y^3-3*y^2-36*x*y-(x^3+2*x+3)

def centralPolynomial (a : ℝ) : ℝ := 8*a^4-a^3-3*a-1

def centralDerivative (a : ℝ) : ℝ := 32*a^3-3*a^2-3

/-- A root of the actual center polynomial is produced by the intermediate
value theorem; it is not an imported numerical approximation. -/
theorem central_root : ∃ a : ℝ, 21/25 < a ∧ a < 43/50 ∧ centralPolynomial a = 0 := by
  have hc : Continuous centralPolynomial := by unfold centralPolynomial; fun_prop
  have hlo : centralPolynomial (21/25) < 0 := by norm_num [centralPolynomial]
  have hhi : 0 < centralPolynomial (43/50) := by norm_num [centralPolynomial]
  obtain ⟨a, ha, heq⟩ := intermediate_value_Icc (by norm_num : (21:ℝ)/25 ≤ 43/50)
    hc.continuousOn ⟨hlo.le, hhi.le⟩
  refine ⟨a, lt_of_le_of_ne ha.1 ?_, lt_of_le_of_ne ha.2 ?_, heq⟩
  · intro h; subst a; linarith
  · intro h; subst a; linarith

/-- Explicit Taylor coefficients and derivative bounds over the certified root interval. -/
theorem central_coefficients {a : ℝ} (ha : 21/25 ≤ a) (hb : a ≤ 43/50) :
    27/2 < centralDerivative a ∧
    0 ≤ 48*a^2-3*a ∧ 48*a^2-3*a ≤ 33 ∧
    0 ≤ 32*a-1 ∧ 32*a-1 ≤ 27 := by
  have hap : 0 ≤ a := by linarith
  have hslo : ((21:ℝ)/25)^2 ≤ a^2 := by gcongr
  have hshi : a^2 ≤ ((43:ℝ)/50)^2 := by gcongr
  have hclo : ((21:ℝ)/25)^3 ≤ a^3 := by gcongr
  unfold centralDerivative
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> linarith

/-- The Taylor expansion uses the actual root equation. -/
theorem c3_taylor_center {a : ℝ} (ha : centralPolynomial a = 0) (x z : ℂ) :
    c3Equation x ((a : ℂ)+z) =
      8*z^4+(32*a-1)*z^3+(48*(a:ℂ)^2-3*a-18*x)*z^2+
      (centralDerivative a-36*x*a-x^3-2*x)*z-
      18*x*(a:ℂ)^2-(x^3+2*x)*a-x^4-2*x^2 := by
  have h : (8*(a:ℂ)^4-(a:ℂ)^3-3*(a:ℂ)-1) = 0 := by
    exact_mod_cast ha
  unfold c3Equation centralDerivative
  push_cast
  linear_combination h

/-- The expansion around i isolates the dominant linear term. -/
theorem c3_taylor_i (u y : ℂ) :
    c3Equation (Complex.I+u) y =
      8*y^4-y^3-18*(Complex.I+u)*y^2-
      (-u+3*Complex.I*u^2+u^3)*y-(2*Complex.I*u+u^2)^2-(3+Complex.I)*y := by
  unfold c3Equation
  ring_nf
  simp [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]
  ring

/-- Robust separation of the three evaluation rows, proved from pointwise
coordinate bounds. No determinant estimate is supplied as a hypothesis. -/
theorem evaluation_det_lower {a : ℝ} {xp xm x0 yp ym y0 : ℂ}
    (ha : 21/25 ≤ a) (hb : a ≤ 43/50)
    (hxp : ‖xp-Complex.I‖ ≤ 1/10) (hxm : ‖xm+Complex.I‖ ≤ 1/10)
    (hx0 : ‖x0‖ ≤ 9/200) (hyp : ‖yp‖ ≤ 3/100) (hym : ‖ym‖ ≤ 3/100)
    (hy0 : ‖y0-(a:ℂ)‖ ≤ 2/25) :
    5/4 < ‖(xp-xm)*y0+yp*(xm-x0)+ym*(x0-xp)‖ := by
  have hap : 0 ≤ a := by linarith
  have haNorm : ‖(a:ℂ)‖ = a := by simp [Complex.norm_real, abs_of_nonneg hap]
  have hxpNorm : ‖xp‖ ≤ 11/10 := by
    calc ‖xp‖ ≤ ‖xp-Complex.I‖+‖Complex.I‖  := by simpa only [norm_sub_rev, add_comm] using norm_le_insert Complex.I xp
         _ ≤ _ := by simp only [Complex.norm_I]; linarith
  have hxmNorm : ‖xm‖ ≤ 11/10 := by
    calc ‖xm‖ ≤ ‖xm-(-Complex.I)‖+‖-Complex.I‖  := by simpa only [norm_sub_rev, add_comm] using norm_le_insert (-Complex.I) xm
         _ ≤ _ := by simp only [norm_neg, Complex.norm_I]; simp only [sub_neg_eq_add]; linarith
  have hy0Norm : ‖y0‖ ≤ 47/50 := by
    calc ‖y0‖ ≤ ‖y0-(a:ℂ)‖+‖(a:ℂ)‖  := by simpa only [norm_sub_rev, add_comm] using norm_le_insert (a:ℂ) y0
         _ ≤ _ := by rw [haNorm]; linarith
  have hd : ‖(xp-xm)-2*Complex.I‖ ≤ 1/5 := by
    have he : (xp-xm)-2*Complex.I = (xp-Complex.I)-(xm+Complex.I) := by ring
    rw [he]
    exact (norm_sub_le _ _).trans (by linarith)
  have hcenter : ‖2*Complex.I*(a:ℂ)‖ = 2*a := by
    rw [norm_mul, norm_mul, haNorm]; norm_num
  have he : ((xp-xm)*y0+yp*(xm-x0)+ym*(x0-xp))-2*Complex.I*(a:ℂ) =
      ((xp-xm)-2*Complex.I)*y0+2*Complex.I*(y0-(a:ℂ))+
        yp*(xm-x0)+ym*(x0-xp) := by ring
  have herror : ‖((xp-xm)*y0+yp*(xm-x0)+ym*(x0-xp))-2*Complex.I*(a:ℂ)‖ ≤
      (1/5)*(47/50)+2*(2/25)+2*(11/10+9/200)*(3/100) := by
    rw [he]
    calc
      _ ≤ ‖((xp-xm)-2*Complex.I)*y0+2*Complex.I*(y0-(a:ℂ))+yp*(xm-x0)‖+
          ‖ym*(x0-xp)‖ := norm_add_le _ _
      _ ≤ (‖((xp-xm)-2*Complex.I)*y0+2*Complex.I*(y0-(a:ℂ))‖+‖yp*(xm-x0)‖)+
          ‖ym*(x0-xp)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ((‖((xp-xm)-2*Complex.I)*y0‖+‖2*Complex.I*(y0-(a:ℂ))‖)+
          ‖yp*(xm-x0)‖)+‖ym*(x0-xp)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ _ := by
        simp only [norm_mul, Complex.norm_I]
        norm_num only [Complex.norm_ofNat]
        have h1 := (norm_sub_le xm x0).trans (add_le_add hxmNorm hx0)
        have h2 := (norm_sub_le x0 xp).trans (add_le_add hx0 hxpNorm)
        have p1 := mul_le_mul hd hy0Norm (norm_nonneg y0) (by norm_num : (0:ℝ) ≤ 1/5)
        have p2 := mul_le_mul hyp h1 (norm_nonneg (xm-x0))
          (by norm_num : (0:ℝ) ≤ 3/100)
        have p3 := mul_le_mul hym h2 (norm_nonneg (x0-xp))
          (by norm_num : (0:ℝ) ≤ 3/100)
        nlinarith
  have hinsert := norm_le_insert
    ((xp-xm)*y0+yp*(xm-x0)+ym*(x0-xp)) (2*Complex.I*(a:ℂ))
  rw [hcenter] at hinsert
  norm_num at herror
  linarith

end ArithCoh.Parshin.HodgePatch
