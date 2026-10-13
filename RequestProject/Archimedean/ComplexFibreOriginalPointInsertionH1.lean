import RequestProject.Archimedean.ComplexFibreOriginalPointInsertionFiltration
import RequestProject.DRR.Divisor.SupportedQuotientH1

/-!
# Supported H1 for the original complex-point insertion

The original point is a section of the proper complex-fibre map, hence a
closed immersion. Its support is the actual affine scheme Spec ℂ, and the
coefficient frames come from the actual pullback of the original line.
The checked supported-cokernel theorem therefore gives H1=0 for the literal
point insertion cokernel and for the last quotient of the original two-point
filtration. No separate localization or acyclicity premise is supplied.

The total product-ideal quotient identification, its two-term cohomological
comparison, and determinant insertion-order coherence remain separate.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The literal complex-rational-point map is a closed immersion, derived
from its section equation and properness of the original complex fibre. -/
theorem complexFibreOriginalPoint_isClosedImmersion
    (p : ComplexRationalPoint C σ) : IsClosedImmersion p.val := by
  letI : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
  haveI : IsClosedImmersion (p.val ≫ complexFibreMap C σ) := by
    rw [p.property]
    infer_instance
  exact IsClosedImmersion.of_comp p.val (complexFibreMap C σ)

variable
  [hExtX : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0})]
  [hExtP : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  [hInjP : EnoughInjectives
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  (L : C.X.Modules) (hL : LocallyRankOne L)

include hExtP hInjP hL

/-- Vanishing for the actual point-insertion cokernel with the original
pulled-back coefficient sheaf and its derived local frames. -/
theorem complexFibreOriginalPointCokernel_H1_subsingleton
    (p : ComplexRationalPoint C σ) :
    Subsingleton ((modAb
      (cokernel (insertionSequence p.val (complexLine C σ L)).f)).H' 1 ⊤) := by
  letI : IsClosedImmersion p.val := complexFibreOriginalPoint_isClosedImmersion C σ p
  exact insertionCokernel_H1_subsingleton p.val (complexLine C σ L)
    (complexLine_locallyRankOne C σ L hL)

/-- The last object of the same original two-point cokernel filtration has
zero H1, including when the original points coincide. -/
theorem complexFibreOriginalPointInsertionFiltration_last_H1_subsingleton
    (p q : ComplexRationalPoint C σ) :
    Subsingleton ((modAb
      (complexFibreOriginalPointInsertionFiltration C σ p q L).X₃).H' 1 ⊤) := by
  change Subsingleton ((modAb
    (cokernel (insertionSequence q.val (complexLine C σ L)).f)).H' 1 ⊤)
  exact complexFibreOriginalPointCokernel_H1_subsingleton C σ L hL q

end ArithCoh.Archimedean
