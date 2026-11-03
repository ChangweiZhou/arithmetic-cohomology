import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardXLF
open Set

/-- Evenness kills the first variation, even before smoothness is invoked. -/
theorem even_deriv_zero (f : ℝ→ℝ) (he : ∀ x, f (-x)=f x) : deriv f 0=0 := by
  have hf : (fun x=>f (-x))=f := funext he
  have hd := deriv_comp_neg (f:=f) (x:=0)
  rw [hf] at hd
  simp only [neg_zero] at hd
  linarith

/-- A genuine Taylor bound, rather than a hypothesis asserting the target rate.
The explicit interval is enough for the positive-parameter Picard family. -/
theorem even_quadratic_bound (f : ℝ→ℝ) (he : ∀ x, f (-x)=f x)
    (hf : ContDiff ℝ 2 f) :
    ∃ C : ℝ, 0≤C ∧ ∀ x ∈ Icc (0:ℝ) 1, |f x-f 0|≤C*x^2 := by
  have hd : derivWithin f (Icc (0:ℝ) 1) 0=0 := by
    rw [(hf.differentiable (by norm_num)).differentiableAt.derivWithin
      (uniqueDiffOn_Icc_zero_one 0 (by simp)),even_deriv_zero f he]
  have ht : ∀ x : ℝ, taylorWithinEval f 1 (Icc (0:ℝ) 1) 0 x=f 0 := by
    intro x
    rw [show (1:ℕ)=0+1 from rfl,taylorWithinEval_succ]
    simp [iteratedDerivWithin_one,hd]
  obtain ⟨C,hC⟩ := exists_taylor_mean_remainder_bound (f:=f) (n:=1)
    (by norm_num : (0:ℝ)≤1) hf.contDiffOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro x hx
  have hh := hC x hx
  rw [ht] at hh
  simp only [sub_zero] at hh
  simpa only [Real.norm_eq_abs,sub_zero] using
    hh.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg x))

/-- Local version for smooth families defined only near the limiting point.
A one-sided C2 interval and ordinary differentiability at its endpoint suffice. -/
theorem even_local_quadratic_bound (f : ℝ→ℝ) (r : ℝ) (hr : 0<r)
    (he : ∀ x, f (-x)=f x) (h0 : DifferentiableAt ℝ f 0)
    (hf : ContDiffOn ℝ 2 f (Icc 0 r)) :
    ∃ C : ℝ, 0≤C ∧ ∀ x ∈ Icc 0 r, |f x-f 0|≤C*x^2 := by
  have hd : derivWithin f (Icc 0 r) 0=0 := by
    rw [h0.derivWithin (uniqueDiffOn_Icc hr 0 (by simp [hr.le])),even_deriv_zero f he]
  have ht : ∀ x : ℝ, taylorWithinEval f 1 (Icc 0 r) 0 x=f 0 := by
    intro x
    rw [show (1:ℕ)=0+1 from rfl,taylorWithinEval_succ]
    simp [iteratedDerivWithin_one,hd]
  obtain ⟨C,hC⟩ := exists_taylor_mean_remainder_bound (f:=f) (n:=1) hr.le hf
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro x hx
  have hh := hC x hx
  rw [ht] at hh
  simp only [sub_zero] at hh
  simpa only [Real.norm_eq_abs] using
    hh.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg x))

/-- The quadratic epsilon rate becomes exactly the claimed t rate. -/
theorem epsilon_square (t : ℝ) (ht : 0≤t) :
    (t^(-(3/4:ℝ)))^2=t^(-(3/2:ℝ)) := by
  rw [← Real.rpow_natCast,← Real.rpow_mul ht]
  congr 1
  norm_num

/-- Quantitative rate after the actual real-power parameter substitution.
Smoothness and evenness are inputs; the error estimate is a conclusion. -/
theorem even_parameter_rate (f : ℝ→ℝ) (he : ∀ x, f (-x)=f x)
    (hf : ContDiff ℝ 2 f) :
    ∃ C : ℝ, 0≤C ∧ ∀ t : ℝ, 1≤t →
      |f (t^(-(3/4:ℝ)))-f 0|≤C*t^(-(3/2:ℝ)) := by
  obtain ⟨C,hC,hbound⟩ := even_quadratic_bound f he hf
  refine ⟨C,hC,?_⟩
  intro t ht
  have ht0 : 0≤t := le_trans (by norm_num) ht
  have hx : t^(-(3/4:ℝ)) ∈ Icc (0:ℝ) 1 :=
    ⟨Real.rpow_nonneg ht0 _,Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num)⟩
  simpa only [epsilon_square t ht0] using hbound _ hx

/-- Local smoothness suffices for the eventual t^(-3/2) estimate. The radius
and eventual threshold are obtained from Taylor and real-power convergence. -/
theorem even_local_eventual_rate (f : ℝ→ℝ) (r : ℝ) (hr : 0<r)
    (he : ∀ x, f (-x)=f x) (h0 : DifferentiableAt ℝ f 0)
    (hf : ContDiffOn ℝ 2 f (Icc 0 r)) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ t : ℝ in Filter.atTop,
      |f (t^(-(3/4:ℝ)))-f 0|≤C*t^(-(3/2:ℝ)) := by
  obtain ⟨C,hC,hbound⟩ := even_local_quadratic_bound f r hr he h0 hf
  refine ⟨C,hC,?_⟩
  have hlim := tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/4)
  have hsmall : ∀ᶠ t : ℝ in Filter.atTop, t^(-(3/4:ℝ))<r :=
    hlim.eventually (Iio_mem_nhds hr)
  filter_upwards [hsmall,Filter.eventually_ge_atTop (0:ℝ)] with t htr ht
  have hx : t^(-(3/4:ℝ)) ∈ Icc 0 r := ⟨Real.rpow_nonneg ht _,htr.le⟩
  simpa only [epsilon_square t ht] using hbound _ hx

end ArithCoh.Parshin.PicardXLF
