import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalInclusionCoherenceClosed
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalQuotientComparison
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalEvaluationKernelLine
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalEvaluationBiproduct
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts

/-!
# Unconditional original incidence quotient, evaluation line and sheaf rank-two SPLITTING

The preceding source has now constructed BOTH genuine original inclusion
coherences on the actual universal ordered double curve, as source-level
theorems deduced from the Cartier generator t1*t2 and the real DRR
kernel multiplication. No arbitrary overlap/inclusion hypotheses remain.

Instantiate the previously constructed actual short-exact COKERNEL
comparisons in the original universal geometry:
  i_*I(j1) ≅ (s2)_* s2^*I1,
  i_*I(j2) ≅ (s1)_* s1^*I2.
These are actual supported O_T-module sheaf objects, including
the collision diagonal; they are not abstract quadratic-algebra models.

Push the supported isomorphisms using the TRUE relative morphism
identities d=i≫pi, s2≫pi=id_B, and the already constructed
canonical evaluation-kernel ideal comparison. This gives
  ker(ev_j1 : d_*O_D→O_B) ≅ s2^*I1
  ker(ev_j2 : d_*O_D→O_B) ≅ s1^*I2.
The receiving lines are independently proved LocallyRankOne from
the actual relative smoothness/section Cartier construction.

Finally, re-use the previous genuine split incidence evaluation
  d_*O_D ≅ ker(ev_ji) ⊞ O_B
and pinned biprod.mapIso to get an ACTUAL isomorphism of sheaves:
  d_*O_D ≅ (s2^*I1) ⊞ O_B,
or in reverse order (s1^*I2) ⊞ O_B.
This uses real maps of sheaves, not only equality of K_0 classes,
generic rank two, or a separateness assumption on the points.

Mathematical next gate: prove that this isomorphism gives a
locally free rank-TWO pushforward over the ACTUAL base B and derive
Flat d / relative length two from finite d using pinned affine
morphism and module-flatness APIs. A sheaf biproduct alone is not
silently promoted to scheme Flat without that comparison.

Source only. No Lean/Lake compilation, no CI, no new branch.
All new declarations U until kernel-certified.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- True original first supported incidence ideal quotient
is the OTHER section's pullback of the FIRST ideal line,
on the whole ordered universal base INCLUDING the diagonal.
No inclusion-coherence hypothesis is supplied. -/
noncomputable def originalUniversalFirstSupportedQuotientIso_proved
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    (complexFibreOriginalOrderedFirstNestedIdealSequence C σ).X₃ ≅
      (complexFibreOriginalOrderedFirstThenSecondInsertion C σ).X₃ :=
  originalUniversalFirstSupportedQuotientIso C σ hSmooth
    (originalUniversalFirstKernelInclusionEquality_proved C σ hSmooth)

/-- Unconditional reverse original incidence supported
quotient from ACTUAL original insertion maps. -/
noncomputable def originalUniversalSecondSupportedQuotientIso_proved
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    (complexFibreOriginalOrderedSecondNestedIdealSequence C σ).X₃ ≅
      (complexFibreOriginalOrderedSecondThenFirstInsertion C σ).X₃ :=
  originalUniversalSecondSupportedQuotientIso C σ hSmooth
    (originalUniversalSecondKernelInclusionEquality_proved C σ hSmooth)

/-- The TRUE first incidence ideal on original D, pushed to B,
is exactly the true restricted first ideal s2^*I1,
with no mathematical coherence premise left. -/
noncomputable def originalUniversalFirstIncidenceIdealBaseLineIso_proved
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleToParameters C σ)).obj
        (complexFibreOriginalOrderedDoubleFirstIncidenceIdeal C σ) ≅
      ((Scheme.Modules.pullback
        (complexFibreOriginalOrderedDoubleSectionSecond C σ)).obj
          (complexFibreOriginalOrderedFirstIdealModule C σ)) :=
  originalUniversalFirstIncidenceIdealBaseLineIso C σ hSmooth
    (originalUniversalFirstKernelInclusionEquality_proved C σ hSmooth)

/-- TRUE original first evaluation KERNEL is the
independently defined rank-one receiving line on B,
with the same source-induced naturality maps. -/
noncomputable def originalUniversalFirstEvaluationKernelLineIso_proved
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    kernel (complexFibreOriginalOrderedFirstSplitEvaluation C σ) ≅
    ((Scheme.Modules.pullback
      (complexFibreOriginalOrderedDoubleSectionSecond C σ)).obj
        (complexFibreOriginalOrderedFirstIdealModule C σ)) :=
  originalUniversalFirstEvaluationKernelLineIso C σ hSmooth
    (originalUniversalFirstKernelInclusionEquality_proved C σ hSmooth)

/-- Reverse original incidence ideal base receiving line,
with no additional parameter besides true smoothness. -/
noncomputable def originalUniversalSecondIncidenceIdealBaseLineIso_proved
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleToParameters C σ)).obj
        (complexFibreOriginalOrderedDoubleSecondIncidenceIdeal C σ) ≅
      ((Scheme.Modules.pullback
        (complexFibreOriginalOrderedDoubleSectionFirst C σ)).obj
          (complexFibreOriginalOrderedSecondIdealModule C σ)) :=
  originalUniversalSecondIncidenceIdealBaseLineIso C σ hSmooth
    (originalUniversalSecondKernelInclusionEquality_proved C σ hSmooth)

/-- Reverse genuine original evaluation kernel line on B. -/
noncomputable def originalUniversalSecondEvaluationKernelLineIso_proved
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    kernel (complexFibreOriginalOrderedSecondSplitEvaluation C σ) ≅
    ((Scheme.Modules.pullback
      (complexFibreOriginalOrderedDoubleSectionFirst C σ)).obj
        (complexFibreOriginalOrderedSecondIdealModule C σ)) :=
  originalUniversalSecondEvaluationKernelLineIso C σ hSmooth
    (originalUniversalSecondKernelInclusionEquality_proved C σ hSmooth)

/-- From original relative smoothness alone, the actual
first incidence evaluation kernel is a genuine line
module on B (not a free module chosen to simulate one). -/
theorem originalUniversalFirstEvaluationKernel_locallyRankOne_proved
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    LocallyRankOne (kernel
      (complexFibreOriginalOrderedFirstSplitEvaluation C σ)) :=
  originalUniversalFirstEvaluationKernel_locallyRankOne C σ hSmooth
    (originalUniversalFirstKernelInclusionEquality_proved C σ hSmooth)

/-- Same for the other original geometric incidence kernel. -/
theorem originalUniversalSecondEvaluationKernel_locallyRankOne_proved
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    LocallyRankOne (kernel
      (complexFibreOriginalOrderedSecondSplitEvaluation C σ)) :=
  originalUniversalSecondEvaluationKernel_locallyRankOne C σ hSmooth
    (originalUniversalSecondKernelInclusionEquality_proved C σ hSmooth)

/-- ORIGINAL finite double structure algebra SHEAF has
an ACTUAL isomorphism to a biproduct of the genuine
receiving invertible Cartier line and the structure sheaf:
   d_*O_D ≅ (s2^*I1) ⊞ O_B.

This is the required original sheaf-level rank-two
extension, even over the nonreduced collision locus. -/
noncomputable def originalUniversalFirstDoubleAlgebraLineBiproduct
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleToParameters C σ)).obj
      (SheafOfModules.unit
        (complexFibreOriginalOrderedDoubleScheme C σ).ringCatSheaf) ≅
      (((Scheme.Modules.pullback
        (complexFibreOriginalOrderedDoubleSectionSecond C σ)).obj
          (complexFibreOriginalOrderedFirstIdealModule C σ)) ⊞
        (SheafOfModules.unit
          (complexFibreOriginalOrderedPairBase C σ).ringCatSheaf)) :=
  (complexFibreOriginalOrderedFirstEvaluationBiproduct C σ) ≪≫
    biprod.mapIso
      (originalUniversalFirstEvaluationKernelLineIso_proved C σ hSmooth)
      (Iso.refl _)

/-- Reverse-order original finite double structure
algebra SHEAF splits with the actual other receiving
Cartier line on the same ordered parameter base B. -/
noncomputable def originalUniversalSecondDoubleAlgebraLineBiproduct
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleToParameters C σ)).obj
      (SheafOfModules.unit
        (complexFibreOriginalOrderedDoubleScheme C σ).ringCatSheaf) ≅
      (((Scheme.Modules.pullback
        (complexFibreOriginalOrderedDoubleSectionFirst C σ)).obj
          (complexFibreOriginalOrderedSecondIdealModule C σ)) ⊞
        (SheafOfModules.unit
          (complexFibreOriginalOrderedPairBase C σ).ringCatSheaf)) :=
  (complexFibreOriginalOrderedSecondEvaluationBiproduct C σ) ≪≫
    biprod.mapIso
      (originalUniversalSecondEvaluationKernelLineIso_proved C σ hSmooth)
      (Iso.refl _)

end ArithCoh.Archimedean
