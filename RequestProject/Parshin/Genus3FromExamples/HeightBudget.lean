import RequestProject.Parshin.PrymAllRational.Closure

/-! Sharp height-budget threshold and margin, retaining the upstream errors.
The independent boundary-height lower estimate remains an explicit premise. -/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.Genus3FromExamples

theorem slope_three_iff {m r : ℝ} (hr : 0 < r) :
    (2+m/r)/9 ≤ (3 : ℝ) ↔ m ≤ 25*r := by
  constructor
  · intro h
    have hd : m/r ≤ 25 := by linarith
    exact (div_le_iff₀ hr).mp hd
  · intro h
    have hd : m/r ≤ 25 := (div_le_iff₀ hr).mpr h
    linarith

/-- A strict height margin follows from the same independent lower estimate;
no bound for `W` is an input. -/
theorem height_margin {m r H W D Clow Ccorr : ℝ}
    (hlow : r*H-Clow ≤ D) (hcorr : |9*W-2*D-m*H| ≤ Ccorr) :
    W-3*D ≤ -((25*r-m)/9)*H + (25*Clow+Ccorr)/9 := by
  have h := (abs_le.mp hcorr).2
  nlinarith

theorem fixed_pencil_margin {H W D Clow Ccorr : ℝ}
    (hlow : 2*H-Clow ≤ D) (hcorr : |9*W-2*D-38*H| ≤ Ccorr) :
    W-3*D ≤ -(4/3 : ℝ)*H + (25*Clow+Ccorr)/9 := by
  have h := height_margin hlow hcorr
  norm_num at h ⊢
  exact h

def pencilSlope (a n t : ℝ) : ℝ :=
  (12*a-n-(2/9 : ℝ)*t)/(n-t)

theorem pencilSlope_rewrite {a n t : ℝ} (h : n-t ≠ 0) :
    pencilSlope a n t = 2/9 + (108*a-11*n)/(9*(n-t)) := by
  unfold pencilSlope
  field_simp
  <;> ring

theorem pencilSlope_difference {a n t u : ℝ} (ht : n-t ≠ 0) (hu : n-u ≠ 0) :
    pencilSlope a n u - pencilSlope a n t =
      (108*a-11*n)*(u-t)/(9*(n-u)*(n-t)) := by
  unfold pencilSlope
  field_simp
  <;> ring

theorem pencilSlope_monotone {a n t u : ℝ}
    (hm : 0 ≤ 108*a-11*n) (htu : t ≤ u) (hu : u < n) :
    pencilSlope a n t ≤ pencilSlope a n u := by
  have ht : 0 < n-t := by linarith
  have hu' : 0 < n-u := by linarith
  have he := pencilSlope_difference (a := a) ht.ne' hu'.ne'
  have hp : 0 ≤ (108*a-11*n)*(u-t)/(9*(n-u)*(n-t)) :=
    div_nonneg (mul_nonneg hm (sub_nonneg.mpr htu))
      (by positivity)
  linarith

theorem frozen_pencil_slopes :
    pencilSlope 3 26 0 = (5/13 : ℝ) ∧
    pencilSlope 3 26 2 = (43/108 : ℝ) ∧
    pencilSlope 3 26 24 = (7/3 : ℝ) := by
  norm_num [pencilSlope]

end ArithCoh.Parshin.Genus3FromExamples
