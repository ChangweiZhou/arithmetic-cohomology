import RequestProject.Parshin.PicardNodeWeierstrass.QuadraticTraceNorm
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Actual integrality removes the trace/norm coordinate hypotheses

The previous `quadratic_coordinates_of_trace_norm` lemma required explicit
base-ring trace and norm witnesses. Here those witnesses are **produced**
from a single `IsIntegral A z` hypothesis in a genuine finite field
extension `Frac(A) -> L`. Both use the field trace/norm, whose integrality
is proved in Mathlib, and the *already proved* integrally-closedness of a
GCD domain A. There is no assumption that the quadratic order itself is
integrally closed.

This leaves only the concrete identification of the field trace and norm
with the quadratic-coordinate formulas.
-/
set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PicardNodeWeierstrass

variable {A : Type*} [CommRing A] [IsDomain A]
    [GCDMonoid A] [DecompositionMonoid A]
variable {L : Type*} [Field L]
    [Algebra A L] [Algebra (FractionRing A) L]
    [IsScalarTower A (FractionRing A) L]
    [FiniteDimensional (FractionRing A) L]

/-- If an element of a finite field extension is integral over the base
GCD domain, and its trace/norm are *computed from* a quadratic expression
`x+y*omega`, then its rational coordinates actually come from the base.

The base-ring trace and norm are not hypotheses: they are constructed
by integrality of the field trace/norm and the known normality of A.
The equations `htrace` and `hnorm` are geometric/algebraic computation
obligations, not integral-lattice premises. -/
theorem quadratic_coordinates_of_integral_field_trace_norm
    (w s : A) (h2 : IsUnit (2 : A))
    (hD : Squarefree (w^2 - 4*s))
    (z : L) (hz : IsIntegral A z)
    (x y : FractionRing A)
    (htrace : Algebra.trace (FractionRing A) L z =
      (2 : FractionRing A) * x +
        algebraMap A (FractionRing A) w * y)
    (hnorm : Algebra.norm (FractionRing A) z =
      x^2 + algebraMap A (FractionRing A) w * x*y +
        algebraMap A (FractionRing A) s*y^2) :
    ∃ u v : A, algebraMap A (FractionRing A) u = x ∧
        algebraMap A (FractionRing A) v = y := by
  let K := FractionRing A
  have htrInt : IsIntegral A (Algebra.trace K L z) :=
    Algebra.isIntegral_trace hz
  have hnmInt : IsIntegral A (Algebra.norm K z) :=
    Algebra.isIntegral_norm K hz
  obtain ⟨tr, htr⟩ :=
    (isIntegrallyClosed_iff K).mp (inferInstance : IsIntegrallyClosed A) htrInt
  obtain ⟨nm, hnm⟩ :=
    (isIntegrallyClosed_iff K).mp (inferInstance : IsIntegrallyClosed A) hnmInt
  apply quadratic_coordinates_of_trace_norm w s h2 hD x y tr nm
  · calc
      (2 : K) * x + algebraMap A K w * y =
          Algebra.trace K L z := htrace.symm
      _ = algebraMap A K tr := htr.symm
  · calc
      x^2 + algebraMap A K w * x*y +
          algebraMap A K s*y^2 =
          Algebra.norm K z := hnorm.symm
      _ = algebraMap A K nm := hnm.symm

end ArithCoh.Parshin.PicardNodeWeierstrass
