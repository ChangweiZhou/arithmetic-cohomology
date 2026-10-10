import RequestProject.Parshin.PicardNodeWeierstrass.SquarefreeDiscriminant
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Squarefree.Basic

/-!
# A rational denominator lemma for squarefree quadratic discriminants

For a GCD domain admitting decomposition into prime factors, a fraction b
whose square times a squarefree element lies in the base ring has no genuine
denominator. This is the UFD arithmetic sublemma in the trace/norm proof of
the normality of a quadratic order.

The proof derives a *reduced* fractional representation and uses the
existing squarefree divisor lemma. It does not assume the desired
integrally closedness of a quadratic extension.
-/
set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PicardNodeWeierstrass

/-- If D is squarefree in a GCD domain and b^2*D belongs to the base ring,
then b is in the base ring. This proof does not assume the result as an
`IsIntegrallyClosed` instance. -/
theorem squarefree_fraction_denominator
    {A : Type*} [CommRing A] [IsDomain A]
    [GCDMonoid A] [DecompositionMonoid A]
    (D : A) (hD : Squarefree D) (b : FractionRing A)
    (hb : ∃ z : A, b ^ 2 * algebraMap A (FractionRing A) D =
        algebraMap A (FractionRing A) z) :
    ∃ a : A, algebraMap A (FractionRing A) a = b := by
  obtain ⟨x, y, hcop, he⟩ :=
    IsLocalization.surj_of_gcd_domain (nonZeroDivisors A) b
  obtain ⟨z, hz⟩ := hb
  have hxy : algebraMap A (FractionRing A) (x * x * D) =
      algebraMap A (FractionRing A) (y * y * z) := by
    calc
      algebraMap A (FractionRing A) (x * x * D) =
          (b * algebraMap A (FractionRing A) y)^2 *
            algebraMap A (FractionRing A) D := by
          simp only [map_mul]
          rw [he]
          ring
      _ = (algebraMap A (FractionRing A) y)^2 *
            (b^2 * algebraMap A (FractionRing A) D) := by ring
      _ = algebraMap A (FractionRing A) (y * y * z) := by
          rw [hz]
          simp [map_mul, pow_two]
  have hxyA : x * x * D = y * y * z :=
    (IsFractionRing.injective A (FractionRing A)) hxy
  have hdiv : y * y ∣ D * (x * x) := by
    refine ⟨z, ?_⟩
    calc
      D * (x * x) = x * x * D := by ring
      _ = y * y * z := hxyA
  have hyx : y ∣ x * x :=
    hD.dvd_of_squarefree_of_mul_dvd_mul_right hdiv
  have hyunit : IsUnit y := by
    rw [isUnit_iff_dvd_one, ← one_pow]
    have hyx2 : y ∣ x ^ 2 := by simpa [pow_two] using hyx
    exact (dvd_gcd hyx2 (dvd_refl y)).trans
      (gcd_pow_left_dvd_pow_gcd.trans
        (pow_dvd_pow_of_dvd (isUnit_iff_dvd_one.mp hcop) _))
  refine ⟨x * (((hyunit.unit : Aˣ)⁻¹ : Aˣ) : A), ?_⟩
  rw [map_mul]
  have coe_map_inv :=
    Units.coe_map_inv
      ((algebraMap A (FractionRing A) : A →* FractionRing A)) hyunit.unit
  simp only [MonoidHom.coe_coe] at coe_map_inv
  rw [← coe_map_inv, eq_comm, Units.eq_mul_inv_iff_mul_eq]
  exact he

end ArithCoh.Parshin.PicardNodeWeierstrass
