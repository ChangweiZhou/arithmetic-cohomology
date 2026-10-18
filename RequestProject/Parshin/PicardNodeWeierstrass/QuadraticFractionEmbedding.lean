import RequestProject.Parshin.PicardNodeWeierstrass.IntegralTraceNormProducer
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Genuine base-change homomorphism of the quadratic order

This maps *each element of the constructed quadratic algebra* into the
quadratic algebra over the coefficient fraction field by mapping its
actual two coordinates. In particular, the map is injective without
assuming integrally closedness of either quadratic algebra.

The eventual source `AdjoinRoot` comparison and the Picard `SeriesNode`
comparison are separate proofs; no normality claim is inserted here.
-/
set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PicardNodeWeierstrass

variable {A : Type*} [CommRing A] [IsDomain A]

abbrev QuadraticFracTarget (a b : A) :=
  QuadraticAlgebra (FractionRing A)
    (algebraMap A (FractionRing A) a)
    (algebraMap A (FractionRing A) b)

/-- Actual coordinatewise coefficient extension, with multiplication
established from the quadratic algebra product rather than postulated. -/
def quadraticFracRingHom (a b : A) :
    QuadraticAlgebra A a b →+* QuadraticFracTarget a b where
  toFun z :=
    ⟨algebraMap A (FractionRing A) z.re,
      algebraMap A (FractionRing A) z.im⟩
  map_zero' := by
    apply QuadraticAlgebra.ext <;> simp
  map_one' := by
    apply QuadraticAlgebra.ext
    · change algebraMap A (FractionRing A) (1:A) = 1
      simp
    · change algebraMap A (FractionRing A) (0:A) = 0
      simp
  map_add' x y := by
    apply QuadraticAlgebra.ext <;> simp
  map_mul' x y := by
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_mul, map_add, map_mul]
    · simp only [QuadraticAlgebra.im_mul, map_add, map_mul]

/-- This is an injection on the actual quadratic rings over any domain. -/
theorem quadraticFracRingHom_injective (a b : A) :
    Function.Injective (quadraticFracRingHom a b) := by
  intro x y h
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  apply QuadraticAlgebra.ext
  · exact (IsFractionRing.injective A (FractionRing A)) hre
  · exact (IsFractionRing.injective A (FractionRing A)) him

/-- Its values on both coefficients, precisely (not just modulo
some polynomial quotient). -/
@[simp] theorem quadraticFracRingHom_re (a b : A)
    (z : QuadraticAlgebra A a b) :
    (quadraticFracRingHom a b z).re =
      algebraMap A (FractionRing A) z.re := rfl

@[simp] theorem quadraticFracRingHom_im (a b : A)
    (z : QuadraticAlgebra A a b) :
    (quadraticFracRingHom a b z).im =
      algebraMap A (FractionRing A) z.im := rfl

end ArithCoh.Parshin.PicardNodeWeierstrass
