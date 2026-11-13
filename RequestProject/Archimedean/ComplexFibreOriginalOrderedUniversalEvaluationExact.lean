import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalIncidenceKernelPushforward
import RequestProject.TwistGeneration.KernelSequences
import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# TRUE short exact base sheaf sequence of original universal double evaluation

The actual original ordered double scheme d:D→B has true incidence
sections j1,j2:B→D. Their geometric evaluations ev_j:d_*O_D→O_B
have actual right inverses O_B→d_*O_D, proved from j≫d=id_B.

This file constructs, in the genuine module sheaf category
on the true original ordered base B:

    0 → ker(ev_j) → d_*O_D → O_B → 0,

and proves SHORT EXACTNESS in both original orders WITHOUT
assuming finite-flatness, rank, distinctness, or a proxy
quadratic algebra. The actual source of the kernel is the
previously constructed pushforward of j.ker on D; its
identification with s2^*I1 is still absent.

Source only, no Lean/Lake/CI, no new branch.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

/-- The actual structure-sheaf evaluation of a genuine
scheme section is a categorical epi with a proved retraction. -/
theorem originalSchemeSectionStructureEvaluation_epi
    {D B : Scheme.{0}} (d : D ⟶ B) (j : B ⟶ D)
    (hj : j ≫ d = 𝟙 B) :
    Epi (originalSchemeSectionStructureEvaluation d j hj) := by
  let f := originalSchemeSectionStructureEvaluation d j hj
  let s := structureSheafMap d
  have hs : s ≫ f =
      𝟙 (SheafOfModules.unit B.ringCatSheaf) :=
    originalSchemeSectionStructureEvaluation_retract d j hj
  constructor
  intro Z g h hgh
  calc
    g = (𝟙 _) ≫ g := (Category.id_comp g).symm
    _ = (s ≫ f) ≫ g := by rw [hs]
    _ = (s ≫ f) ≫ h := by
      rw [Category.assoc, hgh, ← Category.assoc]
    _ = h := by rw [hs, Category.id_comp]

/-- The original evaluation always has an ACTUAL short
exact kernel sequence as sheaf modules ON B. -/
theorem originalSchemeSectionStructureEvaluation_shortExact
    {D B : Scheme.{0}} (d : D ⟶ B) (j : B ⟶ D)
    (hj : j ≫ d = 𝟙 B) :
    (ShortComplex.kernelSequence
      (originalSchemeSectionStructureEvaluation d j hj)).ShortExact := by
  letI : Epi (originalSchemeSectionStructureEvaluation d j hj) :=
    originalSchemeSectionStructureEvaluation_epi d j hj
  exact ArithCoh.TwistGeneration.kernelSequence_shortExact
    (originalSchemeSectionStructureEvaluation d j hj)

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- TRUE ORIGINAL FIRST incidence exact sequence,
defined by the real original relative double scheme. -/
def complexFibreOriginalOrderedFirstEvaluationSequence :
    ShortComplex (complexFibreOriginalOrderedPairBase C σ).Modules :=
  ShortComplex.kernelSequence
    (complexFibreOriginalOrderedFirstSplitEvaluation C σ)

/-- Exactness requires only the actual first section identity;
the nonreduced diagonal is included. -/
theorem complexFibreOriginalOrderedFirstEvaluationSequence_shortExact :
    (complexFibreOriginalOrderedFirstEvaluationSequence C σ).ShortExact :=
  originalSchemeSectionStructureEvaluation_shortExact
    (complexFibreOriginalOrderedDoubleToParameters C σ)
    (complexFibreOriginalOrderedDoubleFirstSection C σ)
    (complexFibreOriginalOrderedDoubleFirstSection_isSection C σ)

/-- TRUE ORIGINAL SECOND incidence kernel sequence on B. -/
def complexFibreOriginalOrderedSecondEvaluationSequence :
    ShortComplex (complexFibreOriginalOrderedPairBase C σ).Modules :=
  ShortComplex.kernelSequence
    (complexFibreOriginalOrderedSecondSplitEvaluation C σ)

/-- Reverse-order exactness of genuine second incidence,
also on the nonreduced collision locus. -/
theorem complexFibreOriginalOrderedSecondEvaluationSequence_shortExact :
    (complexFibreOriginalOrderedSecondEvaluationSequence C σ).ShortExact :=
  originalSchemeSectionStructureEvaluation_shortExact
    (complexFibreOriginalOrderedDoubleToParameters C σ)
    (complexFibreOriginalOrderedDoubleSecondSection C σ)
    (complexFibreOriginalOrderedDoubleSecondSection_isSection C σ)

/-- The left term of the first TRUE original exact row
is canonically pushforward of the real first incidence
ideal sheaf on the original doubled-point scheme D. -/
noncomputable def complexFibreOriginalOrderedFirstEvaluationSequence_leftIso :
    (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleToParameters C σ)).obj
      (complexFibreOriginalOrderedDoubleFirstIncidenceIdeal C σ) ≅
    (complexFibreOriginalOrderedFirstEvaluationSequence C σ).X₁ :=
  complexFibreOriginalOrderedFirstEvaluation_kernelIso C σ

/-- Genuine second incidence ideal pushforward is the left
term of the reverse actual original sheaf-exact row. -/
noncomputable def complexFibreOriginalOrderedSecondEvaluationSequence_leftIso :
    (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleToParameters C σ)).obj
      (complexFibreOriginalOrderedDoubleSecondIncidenceIdeal C σ) ≅
    (complexFibreOriginalOrderedSecondEvaluationSequence C σ).X₁ :=
  complexFibreOriginalOrderedSecondEvaluation_kernelIso C σ

end ArithCoh.Archimedean
