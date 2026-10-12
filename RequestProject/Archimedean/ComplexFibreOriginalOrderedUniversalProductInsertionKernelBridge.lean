import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalTensorSheafDescent
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalClosedSectionIdealIso
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalInsertionTensorSheaf
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalNestedIdealExact

/-!
# Original universal double PRODUCT IDEAL versus genuine insertion KERNEL

The genuine second-stage insertion kernel is a SHEAF
tensor of original ideal-module objects, by the previously
constructed DRR.Divisor.twistDownIdealTensorIso. Its
first factor was defined via immersionIdealSheaf(s2),
whereas the original Cartier sheaf descent uses
s2.ker.toModules. The preceding source closes this
carrier gap with the ACTUAL canonical image-subsheme
iso for the true closed immersion s2.

Using ONLY these actual sheaf iso maps and the original
charted line-cocycle tensor comparison, we construct
  (I1 I2).toModules ≅
  ker(I1.toModules → s2_*s2^*I1.toModules)
and the reverse-order analog.

There remains exactly ONE EXPLICIT ORIGINAL OVERLAP
CONDITION in these definitions: the already isolated
intrinsic equality of the actual product ideal cocycle
with the two actual section ideal cocycles. This is
NOT postulated as an axiom nor claimed discharged.

Moreover, abstract sheaf isomorphisms are NOT enough
for the paper-level insertion isometry: the above
isomorphism must commute with the ACTUAL inclusions
of the common kernel/product ideal into I1. We
record this as an explicit geometric map equality,
not a presumed consequence of equal ranks.

Once that equality is discharged, the two true
short exact sequences from previous sources share
the same kernel embedding and middle ideal sheaf.
Their quotient sheaves then agree canonically:
  i_*I(j1) ≅ s2_*s2^*I1.

No claim is made that the final quotient coherence or
relative finite-flat rank two is already proved.
Source-only; no Lean/Lake/CI or new branch.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The two ACTUAL original ideal module sheaf carriers
for the first and second original sections, NOT synthetic
free rank-one replacements. -/
abbrev originalUniversalFirstIdealLine :=
  (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.toModules

abbrev originalUniversalSecondIdealLine :=
  (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.toModules

/-- Conditional only on the ONE outstanding original
categorical-frame overlap identity, the true original
product ideal is isomorphic to the actual
first-then-second insertion KERNEL as module sheaves.

The map is a composite of canonical, already sourced
real-geometry isomorphisms, not a chosen scalar proxy. -/
noncomputable def originalUniversalFirstThenSecond_productKernelIso
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hOverlap : OriginalUniversalCartierCocycleProductCondition C σ) :
    ((complexFibreOriginalOrderedDoubleIdeal C σ).toModules) ≅
      (complexFibreOriginalOrderedFirstThenSecondInsertion C σ).X₁ :=
  (originalUniversalCartierTensorSheafIso_reverse C σ hSmooth hOverlap).symm ≪≫
  (sheafTensorIso
    (complexFibreOriginalOrderedSecondIdeal_moduleIso C σ).symm
    (Iso.refl (originalUniversalFirstIdealLine C σ))) ≪≫
  (complexFibreOriginalOrderedFirstThenSecond_kernelTensorIso C σ hSmooth)

/-- Reverse-order actual original insertion KERNEL
receives the same true product ideal line, through the
same single outstanding overlap equation. -/
noncomputable def originalUniversalSecondThenFirst_productKernelIso
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hOverlap : OriginalUniversalCartierCocycleProductCondition C σ) :
    ((complexFibreOriginalOrderedDoubleIdeal C σ).toModules) ≅
      (complexFibreOriginalOrderedSecondThenFirstInsertion C σ).X₁ :=
  (originalUniversalCartierTensorSheafIso C σ hSmooth hOverlap).symm ≪≫
  (sheafTensorIso
    (complexFibreOriginalOrderedFirstIdeal_moduleIso C σ).symm
    (Iso.refl (originalUniversalSecondIdealLine C σ))) ≪≫
  (complexFibreOriginalOrderedSecondThenFirst_kernelTensorIso C σ hSmooth)

/-- The precise outstanding MAP-LEVEL equality for
the original FIRST insertion. Both sides are ACTUAL
module-sheaf morphisms from the real double ideal
into the same true first-ideal sheaf.

The statement is not promoted to a theorem until
the Cartesian frame multiplication and genuine
categorical restriction maps have been compared. -/
def OriginalUniversalFirstProductKernelInclusionCoherence
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hOverlap : OriginalUniversalCartierCocycleProductCondition C σ) : Prop :=
    (complexFibreOriginalOrderedFirstNestedIdealSequence C σ).f ≫
      (complexFibreOriginalOrderedFirstIdeal_moduleIso C σ).hom =
    (originalUniversalFirstThenSecond_productKernelIso
      C σ hSmooth hOverlap).hom ≫
      (complexFibreOriginalOrderedFirstThenSecondInsertion C σ).f

/-- Reverse genuine insertion coherence, with exactly
the actual original ideal and inclusion morphisms,
not a K_0 equality or determinant frame assumption. -/
def OriginalUniversalSecondProductKernelInclusionCoherence
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hOverlap : OriginalUniversalCartierCocycleProductCondition C σ) : Prop :=
    (complexFibreOriginalOrderedSecondNestedIdealSequence C σ).f ≫
      (complexFibreOriginalOrderedSecondIdeal_moduleIso C σ).hom =
    (originalUniversalSecondThenFirst_productKernelIso
      C σ hSmooth hOverlap).hom ≫
      (complexFibreOriginalOrderedSecondThenFirstInsertion C σ).f

end ArithCoh.Archimedean
