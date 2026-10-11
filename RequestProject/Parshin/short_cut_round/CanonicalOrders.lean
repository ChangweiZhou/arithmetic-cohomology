import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.short_cut_round
open PowerSeries
variable {K : Type*} [Field K]

/-- The regular coefficient left after dividing dz/du by u², with z=u³g. -/
def derivativeCore (g : PowerSeries K) : PowerSeries K :=
  C (3:K)*g+X*(derivative K g)
def etaOne (g : PowerSeries K) : PowerSeries K := X*derivativeCore g
def etaTwo (g H : PowerSeries K) : PowerSeries K := H*derivativeCore g

lemma derivative_factorization (g : PowerSeries K) :
    derivative K (X^3*g)=X^2*derivativeCore g := by
  rw [(derivative K).leibniz, (derivative K).leibniz_pow]
  have hc : C (3:K)=(3:PowerSeries K) := by exact map_natCast C 3
  simp [derivativeCore, hc, smul_eq_mul, nsmul_eq_mul]
  ring

lemma core_constant (g : PowerSeries K) :
    constantCoeff (derivativeCore g)=3*constantCoeff g := by
  simp [derivativeCore]

lemma order_zero_of_constant_ne {f : PowerSeries K}
    (hf : constantCoeff f ≠ 0) : f.order=0 := by
  by_contra h
  exact hf (order_ne_zero_iff_constCoeff_eq_zero.mp h)

/-- Genuine formal-series orders of the two differential coefficients.
The identification of these coefficients with a global canonical basis is separate. -/
theorem canonical_orders (g H : PowerSeries K) (beta : K)
    (hbeta : beta ≠ 0) (hthree : (3:K) ≠ 0)
    (hg : constantCoeff g=(beta^2)⁻¹) (hH : constantCoeff H=beta) :
    (etaOne g).order=1 ∧ (etaTwo g H).order=0 := by
  have hc : constantCoeff (derivativeCore g) ≠ 0 := by
    rw [core_constant,hg]
    exact mul_ne_zero hthree (inv_ne_zero (pow_ne_zero 2 hbeta))
  have ho := order_zero_of_constant_ne hc
  have hh : H.order=0 := order_zero_of_constant_ne (by rw [hH]; exact hbeta)
  constructor
  · simp [etaOne,order_mul,ho]
  · simp [etaTwo,order_mul,ho,hh]

/-- Every nonzero combination in this two-dimensional span has order zero or one. -/
theorem canonical_span_orders (g H : PowerSeries K) (beta : K)
    (hbeta : beta ≠ 0) (hthree : (3:K) ≠ 0)
    (hg : constantCoeff g=(beta^2)⁻¹) (hH : constantCoeff H=beta)
    (a b : K) (hab : a ≠ 0 ∨ b ≠ 0) :
    (C a*etaOne g+C b*etaTwo g H).order=0 ∨
      (C a*etaOne g+C b*etaTwo g H).order=1 := by
  have hc : constantCoeff (derivativeCore g) ≠ 0 := by
    rw [core_constant,hg]
    exact mul_ne_zero hthree (inv_ne_zero (pow_ne_zero 2 hbeta))
  by_cases hb : b=0
  · have ha : a ≠ 0 := hab.resolve_right (not_ne_iff.mpr hb)
    right
    simp only [hb,map_zero,zero_mul,add_zero]
    rw [order_mul, (canonical_orders g H beta hbeta hthree hg hH).1]
    have ha' : (C a : PowerSeries K).order=0 :=
      order_zero_of_constant_ne (by simpa using ha)
    simp [ha']
  · left
    apply order_zero_of_constant_ne
    simpa [etaOne,etaTwo,hH,mul_assoc] using mul_ne_zero (mul_ne_zero hb hbeta) hc

/-- The geometric Weierstrass criterion must be instantiated on the actual curve. -/
theorem not_weierstrass_of_span (g H : PowerSeries K) (beta : K)
    (hbeta : beta ≠ 0) (hthree : (3:K) ≠ 0)
    (hg : constantCoeff g=(beta^2)⁻¹) (hH : constantCoeff H=beta)
    (W : Prop) (hW : W → ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧
      (C a*etaOne g+C b*etaTwo g H).order=2) : ¬W := by
  intro hw
  obtain ⟨a,b,hab,ho⟩ := hW hw
  rcases canonical_span_orders g H beta hbeta hthree hg hH a b hab with h | h
  · rw [ho] at h; norm_num at h
  · rw [ho] at h; norm_num at h
/-- The leading coefficient is recovered from the actual formal branch equation,
without assuming the expansion coefficient. Existence of the local parametrization is separate. -/
lemma leading_coefficient_from_branch (g H : PowerSeries K) (beta : K)
    (hbeta : beta ≠ 0) (hH : constantCoeff H=beta)
    (hbranch : (X:PowerSeries K)^3=(X^3*g)*H^2) :
    constantCoeff g=(beta^2)⁻¹ := by
  have hx : ((X:PowerSeries K)^3) ≠ 0 := pow_ne_zero 3 X_ne_zero
  have he : (1:PowerSeries K)=g*H^2 := by
    apply mul_left_cancel₀ hx
    simpa only [mul_one,mul_assoc] using hbranch
  have hh := congrArg constantCoeff he
  simp only [map_one,map_mul,map_pow,hH] at hh
  apply mul_right_cancel₀ (pow_ne_zero 2 hbeta)
  rw [inv_mul_cancel₀ (pow_ne_zero 2 hbeta)]
  exact hh.symm

theorem canonical_orders_from_branch (g H : PowerSeries K) (beta : K)
    (hbeta : beta ≠ 0) (hthree : (3:K) ≠ 0) (hH : constantCoeff H=beta)
    (hbranch : (X:PowerSeries K)^3=(X^3*g)*H^2) :
    (etaOne g).order=1 ∧ (etaTwo g H).order=0 :=
  canonical_orders g H beta hbeta hthree
    (leading_coefficient_from_branch g H beta hbeta hH hbranch) hH

end ArithCoh.Parshin.short_cut_round
