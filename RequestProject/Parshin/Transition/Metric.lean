module
public import RequestProject.Parshin.Transition.Arithmetic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Transition
open ArithCoh.Parshin.Horikawa ArithCoh.Parshin.Atlas

/-- Separate delta and Hodge-frame metric inputs; the Gram term cancels. -/
theorem metric_slope {δ modularLog logG L h d0 d1 ε m rδ rm : ℝ}
    (hδ : δ+6*logG = (d0+d1+ε)*L+rδ)
    (hm : modularLog = -m*L+9*logG+rm)
    (ho : m = 2*h+2*d0+6*d1) :
    phi δ modularLog = (4/3*h+1/3*d0+3*d1-ε)*L+
      (12*Real.log (2*Real.pi)-rδ-2/3*rm) := by unfold phi; rw [ho] at hm; nlinarith

theorem continuous_slope_remainder {X : Type*} [TopologicalSpace X]
    {rδ rm : X → ℝ} (hδ : Continuous rδ) (hm : Continuous rm) :
    Continuous (fun x => 12*Real.log (2*Real.pi)-rδ x-2/3*rm x) := by fun_prop

theorem graph_coefficients :
    (8/3:ℝ)*(1/12+1/12) = 4/9 ∧
    (2:ℝ)+4/9 = 22/9 ∧
    (1/3:ℝ)*2-4/9 = 2/9 := by norm_num

/-- Antiderivative of the effective-resistance integrand for a loop. -/
theorem loop_antiderivative (x : ℝ) :
    HasDerivAt (fun y : ℝ => y-2*y^2+4/3*y^3) ((1-2*x)^2) x := by
  convert ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).const_mul 2)).add
    ((hasDerivAt_pow 3 x).const_mul (4/3)) using 1 <;> ring

theorem loop_endpoint : (1/4:ℝ)*((1-2*1^2+4/3*1^3)-(0-2*0^2+4/3*0^3)) = 1/12 := by norm_num

theorem unit_loop_tau : (1/4:ℝ)*(∫ x in (0:ℝ)..1, (1-2*x)^2) = 1/12 := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x (_ : x ∈ Set.uIcc (0:ℝ) 1) => loop_antiderivative x)
    (show IntervalIntegrable (fun x : ℝ => (1-2*x)^2) MeasureTheory.volume 0 1 from
      (by fun_prop : Continuous (fun x : ℝ => (1-2*x)^2)).intervalIntegrable 0 1)
  rw [hi]
  norm_num

def ell (u v a : ℝ) : ℝ :=
  1/2*Real.log (u^2+v^2)+1/2*Real.log (1+a^2)-Real.log |u-a*v|

theorem chordal_product {u v a : ℝ} (ha : a^2 = 1/2)
    (hA : v^2-2*u^2 ≠ 0) :
    ell u v a+ell u v (-a) = Real.log (u^2+v^2)+Real.log 3-Real.log |v^2-2*u^2| := by
  have hp : (u-a*v)*(u-(-a)*v) = -(v^2-2*u^2)/2 := by nlinarith
  have hn : (u-a*v)*(u-(-a)*v) ≠ 0 := by rw [hp]; exact div_ne_zero (neg_ne_zero.mpr hA) (by norm_num)
  have h1 := (mul_ne_zero_iff.mp hn).1
  have h2 := (mul_ne_zero_iff.mp hn).2
  have hl : Real.log |u-a*v|+Real.log |u-(-a)*v| = Real.log |v^2-2*u^2|-Real.log 2 := by
    rw [← Real.log_mul (abs_ne_zero.mpr h1) (abs_ne_zero.mpr h2),← abs_mul,hp,abs_div,abs_neg]
    norm_num
    rw [Real.log_div (abs_ne_zero.mpr hA) (by norm_num),Real.log_abs]
  have h3 : Real.log (3/2:ℝ) = Real.log 3-Real.log 2 := by rw [Real.log_div (by norm_num) (by norm_num)]
  unfold ell
  rw [neg_sq,ha,show (1:ℝ)+1/2=3/2 by norm_num,h3]
  linarith

theorem chordal_zero (u v : ℝ) : ell u v 0 = 1/2*Real.log (u^2+v^2)-Real.log |u| := by simp [ell]

/-- The supplied extension is of the corrected function on the *complete*
compact parameter space, including the three transitions and infinity. -/
theorem corrected_uniform_bound {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] {R : X → ℝ} (hR : Continuous R) :
    ∃ C : ℝ, ∀ x, |R x| ≤ C := compact_remainder_bound hR

/-- Local continuously extending metric remainders and regular chart
corrections glue to a continuous corrected function. Agreement is local,
including the neighborhoods of zero, both real nodes, and infinity. -/
theorem corrected_continuity {X : Type*} [TopologicalSpace X] {R : X → ℝ}
    (hcharts : ∀ x, ∃ rδ rm g : X → ℝ,
      ContinuousAt rδ x ∧ ContinuousAt rm x ∧ ContinuousAt g x ∧
      R =ᶠ[nhds x] (fun y => 12*Real.log (2*Real.pi)-rδ y-2/3*rm y+g y)) :
    Continuous R := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨rδ,rm,g,hδ,hm,hg,heq⟩ := hcharts x
  exact (((continuousAt_const.sub hδ).sub (continuousAt_const.mul hm)).add hg).congr heq.symm

theorem metric_rational {u v : ℤ} {a Φ R : ℝ}
    (hu : u ≠ 0) (ha : a^2 = 1/2)
    (hΦ : Φ = 4/3*ell u v 0+2/9*(ell u v a+ell u v (-a))+R) :
    Φ = 8/9*Real.log ((u:ℝ)^2+(v:ℝ)^2)-4/3*Real.log |(u:ℝ)|-
      2/9*Real.log |(A u v:ℝ)|+2/9*Real.log 3+R := by
  have hn : (v:ℝ)^2-2*(u:ℝ)^2 ≠ 0 := by exact_mod_cast A_ne_zero hu
  rw [chordal_zero,chordal_product ha hn] at hΦ
  norm_num [A] at *; linarith
end ArithCoh.Parshin.Transition
