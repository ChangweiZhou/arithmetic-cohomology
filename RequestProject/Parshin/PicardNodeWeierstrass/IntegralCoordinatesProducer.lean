import RequestProject.Parshin.PicardNodeWeierstrass.IntegralTraceNormProducer
import RequestProject.Parshin.PicardNodeWeierstrass.QuadraticTraceNorm
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# The previously conditional squarefree trace-norm argument, now applied
# to an *arbitrary genuinely integral* quadratic element.

This theorem does not take integral trace/norm as hypotheses. It derives
them from actual integrality using quadratic conjugation, then applies
the already checked squarefree-denominator theorem to recover both
coefficients of the element in the fraction field of the base.
-/
set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PicardNodeWeierstrass

variable {A : Type*} [CommRing A] [IsDomain A]
  [GCDMonoid A] [DecompositionMonoid A] [IsIntegrallyClosed A]

/-- Every element of the quadratic fraction-field algebra integral over
A actually has both coefficients in A, provided the *actual* quadratic
discriminant is squarefree and 2 is a unit.

No integral trace, norm, coefficient or normality premise is assumed.
The theorem is a genuine producer for a quadratic order's normalization. -/
theorem squarefree_quadratic_integral_coordinates
    (w s : A) (h2 : IsUnit (2 : A))
    (hD : Squarefree (w^2-4*s))
    [Algebra A (QuadraticAlgebra (FractionRing A)
      (-(algebraMap A (FractionRing A) s))
      (algebraMap A (FractionRing A) w))]
    [IsScalarTower A (FractionRing A)
      (QuadraticAlgebra (FractionRing A)
        (-(algebraMap A (FractionRing A) s))
        (algebraMap A (FractionRing A) w))]
    (z : QuadraticAlgebra (FractionRing A)
      (-(algebraMap A (FractionRing A) s))
      (algebraMap A (FractionRing A) w))
    (hz : IsIntegral A z) :
    ∃ x y : A,
      algebraMap A (FractionRing A) x = z.re ∧
      algebraMap A (FractionRing A) y = z.im := by
  let F := FractionRing A
  let f : A →+* F := algebraMap A F
  obtain ⟨htr, hnm⟩ :=
    quadratic_integral_trace_norm (A:=A)
      (-(f s)) (f w) z hz
  obtain ⟨tr,htr_eq⟩ :=
    (isIntegrallyClosed_iff (K:=F)).mp
      (inferInstance : IsIntegrallyClosed A) htr
  obtain ⟨nm,hnm_eq⟩ :=
    (isIntegrallyClosed_iff (K:=F)).mp
      (inferInstance : IsIntegrallyClosed A) hnm
  have htrace :
      (2:F)*z.re + f w*z.im = f tr := by
    exact htr_eq.symm
  have hnorm :
      z.re^2 + f w*z.re*z.im + f s*z.im^2 = f nm := by
    calc
      z.re^2 + f w*z.re*z.im + f s*z.im^2 =
          QuadraticAlgebra.norm z := by
        simp only [QuadraticAlgebra.norm_def]
        ring
      _ = f nm := hnm_eq.symm
  exact quadratic_coordinates_of_trace_norm w s h2 hD
    z.re z.im tr nm htrace hnorm

end ArithCoh.Parshin.PicardNodeWeierstrass
