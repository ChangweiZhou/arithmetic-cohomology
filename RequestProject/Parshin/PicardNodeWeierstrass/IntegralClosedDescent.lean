import RequestProject.Parshin.PicardNodeWeierstrass.QuadraticFractionEmbedding
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# Integral-coordinate saturation implies actual integral closedness

This is the terminal algebraic *descent* theorem for the Picard quadratic
normality route. It does not assume normality, a fraction-field equivalence,
or an integral-closure instance for the order being normalized.

A finite algebra embedded in a field is normal when every field element
integral over the original base actually belongs to that finite algebra.
The proof reduces fractions using the genuine fraction-field lift and
integrality transitivity. The hypothesis will be supplied by the
independently proved squarefree quadratic integral-coordinates producer.
-/
set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PicardNodeWeierstrass

/-- A finite actual integral order in a field, whose image contains **all**
elements integral over the base, is integrally closed in its own fraction
field. Fraction-field injectivity is *constructed*, not postulated. -/
theorem integrallyClosed_of_integral_image
    (A B K : Type*) [CommRing A] [CommRing B] [Field K]
    [Algebra A B] [Algebra A K] [Module.Finite A B]
    (f : B →ₐ[A] K) (hf : Function.Injective f)
    (hIntegral : ∀ z : K, IsIntegral A z → ∃ b : B, f b = z) :
    IsIntegrallyClosed B := by
  letI : IsDomain B := hf.isDomain _
  letI : Algebra B K := f.toAlgebra
  letI : IsScalarTower A B K := IsScalarTower.of_algHom f
  letI : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  let g : FractionRing B →ₐ[B] K :=
    IsFractionRing.liftAlgHom (g := Algebra.ofId B K)
      (by
        change Function.Injective (algebraMap B K)
        exact hf)
  apply (isIntegrallyClosed_iff (K := FractionRing B)).mpr
  intro x hx
  have hxB : IsIntegral B (g x) := hx.map g
  have hxA : IsIntegral A (g x) := isIntegral_trans (g x) hxB
  obtain ⟨b,hb⟩ := hIntegral (g x) hxA
  refine ⟨b, ?_⟩
  apply g.injective
  calc
    g (algebraMap B (FractionRing B) b) =
        algebraMap B K b := g.commutes b
    _ = f b := rfl
    _ = g x := hb

end ArithCoh.Parshin.PicardNodeWeierstrass
