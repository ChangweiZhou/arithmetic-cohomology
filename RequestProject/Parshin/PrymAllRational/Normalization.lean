import RequestProject.Parshin.PrymAllRational.Proximity
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PrymAllRational
open PrymFixedModelRealization

def sectionNorm (u v : ℝ) : ℝ := |boundaryHomogeneousValue u v|/(u^2+v^2)^13

theorem sectionNorm_eq_normalizedBoundary {u v : ℝ} (hr : 0 < radialLength u v) :
    sectionNorm u v=normalizedBoundary u v := by
  have hh := boundaryHomogeneousValue_normalize hr
  have hpow : (radialLength u v)^26=(u^2+v^2)^13 := by
    rw [show (26:ℕ)=2*13 by norm_num, pow_mul,radialLength_sq]
  unfold sectionNorm normalizedBoundary
  rw [hh,abs_mul,abs_of_nonneg (pow_nonneg hr.le _),hpow]
  have hden : (u^2+v^2)^13 ≠ 0 := by
    rw [← hpow]
    exact pow_ne_zero _ (ne_of_gt hr)
  exact mul_div_cancel_left₀ _ hden

theorem sectionNorm_scale {a u v : ℝ} (ha : a ≠ 0) :
    sectionNorm (a*u) (a*v)=sectionNorm u v := by
  unfold sectionNorm
  rw [boundaryHomogeneousValue_scale,abs_mul,abs_pow]
  have hden : ((a*u)^2+(a*v)^2)^13=a^26*(u^2+v^2)^13 := by ring
  rw [hden,show |a|^26=a^26 by exact (show Even (26:ℕ) by decide).pow_abs a]
  exact mul_div_mul_left _ _ (pow_ne_zero _ ha)
end ArithCoh.Parshin.PrymAllRational
