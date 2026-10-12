import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalCartierCocycleClosed
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalProductInsertionKernelBridge

/-!
# UNCONDITIONAL ORIGINAL universal double ideal versus insertion kernel ISOMORPHISM

The former "first missing" Cartier cocycle identity has now been
derived from literal generating-section coordinates and
cancellation in the actual ideal module sheaf on arbitrary opens.
Consequently no caller has to supply any of the previously
unproved original overlap conditions.

Compose:
(1) real original global double-ideal tensor SHEAF iso
      I2.toModules ⊗ I1.toModules ≅ ID.toModules
    from the original common Cartier sheaf atlas;
(2) actual canonical identification of the true
    closed section ideal module with immersionIdealSheaf;
(3) the independently constructed DRR.Divisor
    multiplication iso from the true tensor sheaf to
    the actual second-insertion categorical kernel.

This yields unconditional (under original relative
smoothness) genuine O_T-module SHEAF isomorphisms:
    ID.toModules ≅ ker(I1→s2_*s2^*I1),
    ID.toModules ≅ ker(I2→s1_*s1^*I2).

These are original geometric carriers, including the
nonreduced diagonal; they are not numerical rank results.

Remaining precisely one map-level condition:
the newly constructed line isomorphisms must respect the
ACTUAL respective embeddings in I1 and I2. Once shown,
the source-level exact original nested ideal and
iterated insertion rows yield the quotient comparison
i_*I(j1) ≅ s2_*s2^*I1 and reverse.

Thus an unconditional ISOMORPHISM of sheaf objects is
now constructed; equality of the two original inclusion
morphisms is not incorrectly inferred.

Source only, no Lean/Lake/CI; no new branch.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- ORIGINAL first/second true universal point insertion:
the kernel is the actual product ideal SHEAF on T,
with no conditional Cartier overlap parameter. -/
noncomputable def originalUniversalFirstThenSecond_productKernelIso_proved
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    ((complexFibreOriginalOrderedDoubleIdeal C σ).toModules) ≅
      (complexFibreOriginalOrderedFirstThenSecondInsertion C σ).X₁ :=
  originalUniversalFirstThenSecond_productKernelIso C σ hSmooth
    (originalUniversalCartierCocycleProduct_proved C σ)

/-- Reverse-order true original double product ideal
versus actual second/first insertion categorical kernel,
also without an overlap assumption. -/
noncomputable def originalUniversalSecondThenFirst_productKernelIso_proved
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    ((complexFibreOriginalOrderedDoubleIdeal C σ).toModules) ≅
      (complexFibreOriginalOrderedSecondThenFirstInsertion C σ).X₁ :=
  originalUniversalSecondThenFirst_productKernelIso C σ hSmooth
    (originalUniversalCartierCocycleProduct_proved C σ)

/-- The remaining ACTUAL original inclusion comparison,
now without any cocycle premise: one concrete equality
of morphisms from the real double ideal module into the
true original first-section ideal module. -/
def OriginalUniversalFirstKernelInclusionEquality
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) : Prop :=
    (complexFibreOriginalOrderedFirstNestedIdealSequence C σ).f ≫
      (complexFibreOriginalOrderedFirstIdeal_moduleIso C σ).hom =
    (originalUniversalFirstThenSecond_productKernelIso_proved C σ hSmooth).hom ≫
      (complexFibreOriginalOrderedFirstThenSecondInsertion C σ).f

/-- Second-order original actual inclusion comparison:
the reverse genuinely global ideal-kernel map equation. -/
def OriginalUniversalSecondKernelInclusionEquality
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) : Prop :=
    (complexFibreOriginalOrderedSecondNestedIdealSequence C σ).f ≫
      (complexFibreOriginalOrderedSecondIdeal_moduleIso C σ).hom =
    (originalUniversalSecondThenFirst_productKernelIso_proved C σ hSmooth).hom ≫
      (complexFibreOriginalOrderedSecondThenFirstInsertion C σ).f

end ArithCoh.Archimedean
