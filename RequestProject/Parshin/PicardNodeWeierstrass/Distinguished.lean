import RequestProject.Parshin.PicardNodeWeierstrass.IntegralPolynomial
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardNodeWeierstrass
open Polynomial
variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
local instance coefficientAlgebra : Algebra (PowerSeries R) (PowerSeries (PowerSeries R)) :=
  @PowerSeries.instAlgebra (PowerSeries R) (PowerSeries R) _ _ (Algebra.id _)
lemma integralNodePolynomial_degree (s : R) : (integralNodePolynomial s).natDegree = 2 := by
  unfold integralNodePolynomial
  compute_degree!
lemma integralNodePolynomial_distinguished (s : R) (hs : s ∈ IsLocalRing.maximalIdeal R) :
    (integralNodePolynomial s).IsDistinguishedAt (IsLocalRing.maximalIdeal (PowerSeries R)) where
  monic := integralNodePolynomial_monic s
  mem := by
    intro n hn
    rw [integralNodePolynomial_degree] at hn
    have hc : PowerSeries.C s ∈ IsLocalRing.maximalIdeal (PowerSeries R) := by
      simpa only [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,
        PowerSeries.isUnit_iff_constantCoeff,PowerSeries.constantCoeff_C] using hs
    have hx : PowerSeries.X ∈ IsLocalRing.maximalIdeal (PowerSeries R) := by
      simp only [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,
        PowerSeries.isUnit_iff_constantCoeff,PowerSeries.constantCoeff_X,not_isUnit_zero]
      trivial
    interval_cases n
    · simpa [integralNodePolynomial] using hc
    · simpa [integralNodePolynomial] using (IsLocalRing.maximalIdeal (PowerSeries R)).neg_mem hx

/-- The actual Weierstrass comparison. The coefficient completeness instance
is explicitly the still-unproduced input. -/
def weierstrass_root_equiv (s : R) (hs : s ∈ IsLocalRing.maximalIdeal R)
    [IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries R)) (PowerSeries R)] :
    AdjoinRoot (integralNodePolynomial s) ≃+*
      PowerSeries (PowerSeries R) ⧸ Ideal.span {(integralNodePolynomial s : PowerSeries (PowerSeries R))} :=
  (integralNodePolynomial_distinguished s hs).algEquivQuotient.toRingEquiv

variable [IsPrincipalIdealRing R]
theorem iterated_quadratic_domain (s : R) (hs : s ≠ 0)
    (hm : s ∈ IsLocalRing.maximalIdeal R) (hchar : (2 : R) ≠ 0)
    [IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries R)) (PowerSeries R)] :
    IsDomain (PowerSeries (PowerSeries R) ⧸
      Ideal.span {(integralNodePolynomial s : PowerSeries (PowerSeries R))}) := by
  letI := integral_root_algebra_domain s hs hm hchar
  exact (weierstrass_root_equiv s hm).symm.injective.isDomain _
end ArithCoh.Parshin.PicardNodeWeierstrass
