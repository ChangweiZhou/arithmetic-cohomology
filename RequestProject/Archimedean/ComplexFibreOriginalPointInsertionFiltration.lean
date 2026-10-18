import RequestProject.Archimedean.AlgebraicFibres
import RequestProject.DRR.Divisor.DoubleInsertionCokernel

/-!
# The original complex-point insertion cokernel filtration

The two maps are the actual `Spec ℂ`-valued points of the original complex
fibre, and the coefficient sheaf is its actual pullback of the supplied
arithmetic module. The checked general cokernel filtration gives a global
short exact sheaf row and both literal projection squares, including when
the two points coincide. No exact row or map compatibility is supplied.

Identifying the total quotient with the product-ideal double-point sheaf,
transporting to cohomology, and proving graded determinant coherence are
separate steps. In particular this file makes no H1-vanishing claim.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (p q : ComplexRationalPoint C σ) (L : C.X.Modules)

/-- The two original point maps acting on the original pulled-back module. -/
abbrev complexFibreOriginalPointInsertionFiltration :
    ShortComplex (complexFibre C σ).Modules :=
  doubleInsertionCokernel p.val q.val (complexLine C σ L)

/-- Actual global sheaf exactness, with no distinct-point assumption. -/
theorem complexFibreOriginalPointInsertionFiltration_shortExact :
    (complexFibreOriginalPointInsertionFiltration C σ p q L).ShortExact :=
  doubleInsertionCokernel_shortExact p.val q.val (complexLine C σ L)

/-- The first quotient map is induced by the literal second insertion. -/
@[reassoc (attr := simp)]
theorem complexFibreOriginalPointInsertionFiltration_first_π :
    cokernel.π (firstInsertion p.val q.val (complexLine C σ L)) ≫
        (complexFibreOriginalPointInsertionFiltration C σ p q L).f =
      (insertionSequence q.val (complexLine C σ L)).f ≫
        cokernel.π ((insertionSequence p.val
          (twistDown q.val (complexLine C σ L))).f ≫
            (insertionSequence q.val (complexLine C σ L)).f) :=
  doubleInsertionCokernel_first_π p.val q.val (complexLine C σ L)

/-- The last quotient map is induced by the identity on the original module. -/
@[reassoc (attr := simp)]
theorem complexFibreOriginalPointInsertionFiltration_second_π :
    cokernel.π ((insertionSequence p.val
        (twistDown q.val (complexLine C σ L))).f ≫
          (insertionSequence q.val (complexLine C σ L)).f) ≫
      (complexFibreOriginalPointInsertionFiltration C σ p q L).g =
        cokernel.π (insertionSequence q.val (complexLine C σ L)).f :=
  doubleInsertionCokernel_second_π p.val q.val (complexLine C σ L)

end ArithCoh.Archimedean
