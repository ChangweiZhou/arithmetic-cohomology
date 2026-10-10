import RequestProject.Parshin.PicardNodeWeierstrass.QuadraticTraceNorm
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Genuine trace and norm from integrality in a quadratic algebra

No trace, norm, rational coefficient or target-normality conclusion is assumed.
For an integral element of the *actual* quadratic algebra, conjugation is
a base-linear ring automorphism. Thus the trace and norm are integral over
the original coefficient ring and can be pulled back along the injective
coefficient map.

This is the missing producer before the previously proved squarefree
discriminant denominator and coordinate theorems can be applied to the
Picard complete node.
-/
set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PicardNodeWeierstrass

variable {A K : Type*} [CommRing A] [CommRing K]
  [Algebra A K] (a b : K)
  [Algebra A (QuadraticAlgebra K a b)]
  [IsScalarTower A K (QuadraticAlgebra K a b)]

/-- The canonical quadratic conjugation fixes the *actual* coefficient
algebra, not merely the prime subring. -/
theorem quadratic_conjugation_fixes_base :
    (starRingEnd (QuadraticAlgebra K a b)).comp
        (algebraMap A (QuadraticAlgebra K a b)) =
      algebraMap A (QuadraticAlgebra K a b) := by
  apply RingHom.ext
  intro r
  change star (algebraMap A (QuadraticAlgebra K a b) r) =
    algebraMap A (QuadraticAlgebra K a b) r
  have hc : algebraMap A (QuadraticAlgebra K a b) r =
      algebraMap K (QuadraticAlgebra K a b) (algebraMap A K r) :=
    IsScalarTower.algebraMap_apply A K (QuadraticAlgebra K a b) r
  rw [hc]
  apply QuadraticAlgebra.ext
  · simp only [QuadraticAlgebra.re_star, QuadraticAlgebra.algebraMap_re]
    ring
  · simp only [QuadraticAlgebra.im_star, QuadraticAlgebra.algebraMap_im]
    ring

/-- The genuine quadratic conjugate of an integral element is integral over
the *same* base ring. -/
theorem quadratic_conjugate_integral
    (z : QuadraticAlgebra K a b)
    (hz : IsIntegral A z) :
    IsIntegral A (star z) := by
  have hcomm :
      (algebraMap A (QuadraticAlgebra K a b)).comp (RingHom.id A) =
        (starRingEnd (QuadraticAlgebra K a b)).comp
          (algebraMap A (QuadraticAlgebra K a b)) := by
    simpa using (quadratic_conjugation_fixes_base (A:=A) a b).symm
  exact IsIntegral.map_of_comp_eq (RingHom.id A)
    (starRingEnd (QuadraticAlgebra K a b)) hcomm hz

/-- Unlike an assumed trace/norm profile, these *actual* coefficient-ring
integrality statements follow from the given integral element by conjugation
and injection of the coefficient map. They hold in arbitrary characteristic. -/
theorem quadratic_integral_trace_norm
    (z : QuadraticAlgebra K a b)
    (hz : IsIntegral A z) :
    IsIntegral A ((2:K)*z.re + b*z.im) ∧
      IsIntegral A (QuadraticAlgebra.norm z) := by
  let Q := QuadraticAlgebra K a b
  have hzstar : IsIntegral A (star z) :=
    quadratic_conjugate_integral (A:=A) a b z hz
  have htrace_eq :
      z + star z =
        algebraMap K Q ((2:K)*z.re + b*z.im) := by
    apply QuadraticAlgebra.ext
    · change z.re + (z.re + b*z.im) =
        (2:K)*z.re + b*z.im
      ring
    · change z.im + -z.im = (0:K)
      ring
  have htrace : IsIntegral A (algebraMap K Q ((2:K)*z.re+b*z.im)) := by
    rw [←htrace_eq]
    exact hz.add hzstar
  have hnorm : IsIntegral A (algebraMap K Q (QuadraticAlgebra.norm z)) := by
    rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    exact hz.mul hzstar
  let baseAlgHom : K →ₐ[A] (QuadraticAlgebra K a b) :=
    { toRingHom := algebraMap K (QuadraticAlgebra K a b)
      commutes' := fun r =>
        (IsScalarTower.algebraMap_apply A K (QuadraticAlgebra K a b) r).symm }
  have hcoe : Function.Injective baseAlgHom :=
    QuadraticAlgebra.algebraMap_injective
  constructor
  · exact (isIntegral_algHom_iff baseAlgHom hcoe).mp htrace
  · exact (isIntegral_algHom_iff baseAlgHom hcoe).mp hnorm

end ArithCoh.Parshin.PicardNodeWeierstrass
