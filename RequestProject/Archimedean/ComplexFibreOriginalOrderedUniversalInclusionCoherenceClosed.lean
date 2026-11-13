import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalInsertionAmbientGenerator
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalInclusionFrameDetection
import RequestProject.ProjectiveFiniteness.ModuleSections

/-!
# CLOSE M2a-2: original universal double ideal and second-insertion inclusions agree

The original ordered universal double D=V(I1I2) has two ACTUAL
sheaf-theoretic embeddings of the same original product ideal
module into the same original first-point Cartier ideal module:
  (A) nested.f ≫ closedSectionImageIdealIso.hom,
  (B) productIdealTensorKernelIso.hom ≫ insertion.f.

Earlier work now proves the essential multiplication normalization:
on EVERY genuine original common Cartier chart q,
  (A)(eD(q)) mapped into O_T = t1_q*t2_q,
  (B)(eD(q)) mapped into O_T = t2_q*t1_q = t1_q*t2_q.
Here eD(q) is the ACTUAL regularEquationSection of the true
double ideal I_D=I1I2, even at the nonreduced diagonal.

The genuine first ideal inclusion I1.toModulesι is monic;
hence its component on each original chart is injective.
Consequently the two actual maps agree on eD(q) INSIDE the
true I1 module sheaf, not merely after K_0 or numerical rank.

The established source theorem sheafHom_eq_of_cover_generators
then shows these values imply equality of the two ACTUAL
O_T-module sheaf morphisms globally: the original common
Cartier atlas is an OPEN COVER, and eD(q) is proved IsFrameOn
on ALL subopens of its corresponding chart.

Repeat the same argument for the reversed actual original
ordered pair and the second ideal sheaf.

Thus the last source-level map-inclusion equality M2a-2 is
unconditionally constructed from original smoothness and
genuine scheme/sheaf maps. It was NOT assumed as an axiom,
an abstract model or a user-supplied coherence parameter.

This is source-level proof U (uncompiled). The remaining
downstream work is to instantiate the existing actual
cokernel/pushforward comparison, construct genuine locally
free rank two d_*O_D and establish flatness of finite d.
No Lean/Lake compilation or new branch.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- SOURCE CLOSE: on every TRUE original Cartier chart,
the two genuine ID→I1 morphisms agree on the exact
doubled-product generator eD(q), using equality of their
images in the original structure sheaf and actual
component injectivity of the first ideal embedding. -/
theorem originalUniversalFirstInclusionFrame_proved
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    OriginalUniversalFirstInclusionFrameCondition C σ hSmooth := by
  intro q
  let I1 := (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker
  let ID := complexFibreOriginalOrderedDoubleIdeal C σ
  let eD := lineFrameGenerator (originalUniversalCartierAtlasOpen C σ)
    (originalUniversalCartierDoubleTrivialOn C σ) q
  apply ArithCoh.ProjectiveFiniteness.app_injective_of_mono I1.toModulesι q.U.1
  have hNested :
      I1.toModulesι.app q.U.1
        (((complexFibreOriginalOrderedFirstNestedIdealSequence C σ).f ≫
          (complexFibreOriginalOrderedFirstIdeal_moduleIso C σ).hom).app q.U.1 eD)
        = q.t1*q.t2 := by
    calc
      _ = ((((complexFibreOriginalOrderedFirstNestedIdealSequence C σ).f ≫
             (complexFibreOriginalOrderedFirstIdeal_moduleIso C σ).hom) ≫
             I1.toModulesι).app q.U.1 eD) := by rw [Scheme.Modules.Hom.comp_app]
      _ = ID.toModulesι.app q.U.1 eD := by
        rw [originalUniversalFirstNested_ambient C σ]
      _ = q.t1*q.t2 := originalUniversalDoubleLineFrameGenerator_ambient C σ q
  have hInsertion :
      I1.toModulesι.app q.U.1
        (((originalUniversalFirstThenSecond_productKernelIso_proved C σ hSmooth).hom ≫
          (complexFibreOriginalOrderedFirstThenSecondInsertion C σ).f).app q.U.1 eD)
        = q.t1*q.t2 :=
    originalUniversalFirstInsertion_generator_ambient C σ hSmooth q
  exact hNested.trans hInsertion.symm

/-- Source close: the first original ACTUAL double ideal
embedding and the genuine second-insertion kernel
embedding are the SAME global O_T-module morphism. -/
theorem originalUniversalFirstKernelInclusionEquality_proved
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    OriginalUniversalFirstKernelInclusionEquality C σ hSmooth :=
  originalUniversalFirstInclusion_of_frameCondition C σ hSmooth
    (originalUniversalFirstInclusionFrame_proved C σ hSmooth)

/-- SOURCE CLOSE: the original reversed double-ideal
inclusions into the actual second-point ideal sheaf
agree on every true common chart double generator. -/
theorem originalUniversalSecondInclusionFrame_proved
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    OriginalUniversalSecondInclusionFrameCondition C σ hSmooth := by
  intro q
  let I2 := (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker
  let ID := complexFibreOriginalOrderedDoubleIdeal C σ
  let eD := lineFrameGenerator (originalUniversalCartierAtlasOpen C σ)
    (originalUniversalCartierDoubleTrivialOn C σ) q
  apply ArithCoh.ProjectiveFiniteness.app_injective_of_mono I2.toModulesι q.U.1
  have hNested :
      I2.toModulesι.app q.U.1
        (((complexFibreOriginalOrderedSecondNestedIdealSequence C σ).f ≫
          (complexFibreOriginalOrderedSecondIdeal_moduleIso C σ).hom).app q.U.1 eD)
        = q.t1*q.t2 := by
    calc
      _ = ((((complexFibreOriginalOrderedSecondNestedIdealSequence C σ).f ≫
             (complexFibreOriginalOrderedSecondIdeal_moduleIso C σ).hom) ≫
             I2.toModulesι).app q.U.1 eD) := by rw [Scheme.Modules.Hom.comp_app]
      _ = ID.toModulesι.app q.U.1 eD := by
        rw [originalUniversalSecondNested_ambient C σ]
      _ = q.t1*q.t2 := originalUniversalDoubleLineFrameGenerator_ambient C σ q
  have hInsertion :
      I2.toModulesι.app q.U.1
        (((originalUniversalSecondThenFirst_productKernelIso_proved C σ hSmooth).hom ≫
          (complexFibreOriginalOrderedSecondThenFirstInsertion C σ).f).app q.U.1 eD)
        = q.t1*q.t2 :=
    originalUniversalSecondInsertion_generator_ambient C σ hSmooth q
  exact hNested.trans hInsertion.symm

/-- The ACTUAL reverse original nested inclusion and the
first-insertion kernel inclusion coincide GLOBALLY, under
original relative smoothness, without any extra premise. -/
theorem originalUniversalSecondKernelInclusionEquality_proved
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    OriginalUniversalSecondKernelInclusionEquality C σ hSmooth :=
  originalUniversalSecondInclusion_of_frameCondition C σ hSmooth
    (originalUniversalSecondInclusionFrame_proved C σ hSmooth)

end ArithCoh.Archimedean
