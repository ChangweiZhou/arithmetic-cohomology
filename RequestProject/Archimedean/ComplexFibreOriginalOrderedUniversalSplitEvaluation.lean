import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalIncidenceEvaluation
import RequestProject.RelativeCanonical.ConormalSheaf
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Split section evaluation for the ORIGINAL finite ordered double-point algebra

A scheme section j:B→D of a genuine structure morphism d:D→B
induces a sheaf morphism from the actual algebra module
    d_* O_D → O_B,
by direct image of the original structure-sheaf map of j.
There is a canonical map
    O_B → d_* O_D
induced by d itself.

The composite is the IDENTITY because j≫d = id_B
as a genuine scheme morphism. This is a completely geometric
split-epimorphism statement and does NOT rely on finite
flatness, reduced fibres, or a chosen quadratic basis.

We construct the categorical evaluation through the PINNED
pushforward composition/congruence/id isomorphisms, then prove
the retraction from the original scheme section law.

Specializing to BOTH genuine incidence sections j1,j2 of
the previously constructed finite original universal ordered
double subscheme gives two independent canonical retractions

  O_B → d_* O_D → O_B = id.

Thus both original geometric point-evaluation maps have
a retraction, even along the diagonal. A split projection
alone still does NOT prove that its kernel is invertible
or that d_*O_D has rank 2; precisely that kernel/source
identification is the remaining flatness bridge.

Source-only, no Lean/Lake/CI and no new branch.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

/-- Genuine section-induced morphism on structure sheaves,
transported through actual composition, equality of the
section composite with the identity, and identity pushforward. -/
noncomputable def originalSchemeSectionStructureEvaluation
    {D B : Scheme.{0}} (d : D ⟶ B) (j : B ⟶ D)
    (hj : j ≫ d = 𝟙 B) :
    (Scheme.Modules.pushforward d).obj
      (SheafOfModules.unit D.ringCatSheaf) ⟶
    SheafOfModules.unit B.ringCatSheaf :=
  (Scheme.Modules.pushforward d).map (structureSheafMap j) ≫
    (Scheme.Modules.pushforwardComp j d).hom.app
      (SheafOfModules.unit B.ringCatSheaf) ≫
    (Scheme.Modules.pushforwardCongr hj).hom.app
      (SheafOfModules.unit B.ringCatSheaf) ≫
    (Scheme.Modules.pushforwardId B).hom.app
      (SheafOfModules.unit B.ringCatSheaf)

/-- Transport of the structure-sheaf map of an endomorphism equal to the
identity, through the pinned congruence and identity pushforward isomorphisms,
is the identity. -/
theorem structureSheafMap_pushforwardCongr_id
    {B : Scheme.{0}} (f : B ⟶ B) (hf : f = 𝟙 B) :
    structureSheafMap f ≫
      (Scheme.Modules.pushforwardCongr hf).hom.app
        (SheafOfModules.unit B.ringCatSheaf) ≫
      (Scheme.Modules.pushforwardId B).hom.app
        (SheafOfModules.unit B.ringCatSheaf) = 𝟙 _ := by
  subst hf
  apply Scheme.Modules.hom_ext
  intro U
  ext r
  erw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.pushforwardCongr_hom_app_app,
    Scheme.Modules.pushforwardId_hom_app_app]
  simp [structureSheafMap]
  rfl

/-- The structure-sheaf maps compose through the pinned pushforward
composition isomorphism. -/
theorem structureSheafMap_comp_pushforwardComp
    {D B : Scheme.{0}} (d : D ⟶ B) (j : B ⟶ D) :
    structureSheafMap d ≫ (Scheme.Modules.pushforward d).map (structureSheafMap j) ≫
      (Scheme.Modules.pushforwardComp j d).hom.app
        (SheafOfModules.unit B.ringCatSheaf) = structureSheafMap (j ≫ d) :=
  rfl

/-- The original structure-sheaf map of the actual morphism
d is a section of the evaluation map induced by any true
scheme section j. The proof reduces the sheaf-map identity
to the ACTUAL composition law for j≫d=id. -/
theorem originalSchemeSectionStructureEvaluation_retract
    {D B : Scheme.{0}} (d : D ⟶ B) (j : B ⟶ D)
    (hj : j ≫ d = 𝟙 B) :
    structureSheafMap d ≫
      originalSchemeSectionStructureEvaluation d j hj =
        𝟙 (SheafOfModules.unit B.ringCatSheaf) := by
  unfold originalSchemeSectionStructureEvaluation
  rw [← structureSheafMap_pushforwardCongr_id (j ≫ d) hj,
    ← structureSheafMap_comp_pushforwardComp d j]
  simp only [Category.assoc]

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The FIRST original ordered point evaluation, constructed
from the real finite scheme's incidence section without a
chosen coordinate algebra, and admitting a canonical section. -/
noncomputable def complexFibreOriginalOrderedFirstSplitEvaluation :
    (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleToParameters C σ)).obj
      (SheafOfModules.unit
        (complexFibreOriginalOrderedDoubleScheme C σ).ringCatSheaf) ⟶
    SheafOfModules.unit
      (complexFibreOriginalOrderedPairBase C σ).ringCatSheaf :=
  originalSchemeSectionStructureEvaluation
    (complexFibreOriginalOrderedDoubleToParameters C σ)
    (complexFibreOriginalOrderedDoubleFirstSection C σ)
    (complexFibreOriginalOrderedDoubleFirstSection_isSection C σ)

/-- The same first evaluation is SPLIT by the actual
original relative structure-sheaf map O_B→d_*O_D. -/
theorem complexFibreOriginalOrderedFirstSplitEvaluation_retract :
    structureSheafMap (complexFibreOriginalOrderedDoubleToParameters C σ) ≫
      complexFibreOriginalOrderedFirstSplitEvaluation C σ =
        𝟙 (SheafOfModules.unit
          (complexFibreOriginalOrderedPairBase C σ).ringCatSheaf) :=
  originalSchemeSectionStructureEvaluation_retract
    (complexFibreOriginalOrderedDoubleToParameters C σ)
    (complexFibreOriginalOrderedDoubleFirstSection C σ)
    (complexFibreOriginalOrderedDoubleFirstSection_isSection C σ)

/-- SECOND actual original point evaluation on the very same
double algebra sheaf, without assuming its rank is two. -/
noncomputable def complexFibreOriginalOrderedSecondSplitEvaluation :
    (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleToParameters C σ)).obj
      (SheafOfModules.unit
        (complexFibreOriginalOrderedDoubleScheme C σ).ringCatSheaf) ⟶
    SheafOfModules.unit
      (complexFibreOriginalOrderedPairBase C σ).ringCatSheaf :=
  originalSchemeSectionStructureEvaluation
    (complexFibreOriginalOrderedDoubleToParameters C σ)
    (complexFibreOriginalOrderedDoubleSecondSection C σ)
    (complexFibreOriginalOrderedDoubleSecondSection_isSection C σ)

/-- The second point evaluation also has the TRUE same
structure-sheaf splitting, including at collision. -/
theorem complexFibreOriginalOrderedSecondSplitEvaluation_retract :
    structureSheafMap (complexFibreOriginalOrderedDoubleToParameters C σ) ≫
      complexFibreOriginalOrderedSecondSplitEvaluation C σ =
        𝟙 (SheafOfModules.unit
          (complexFibreOriginalOrderedPairBase C σ).ringCatSheaf) :=
  originalSchemeSectionStructureEvaluation_retract
    (complexFibreOriginalOrderedDoubleToParameters C σ)
    (complexFibreOriginalOrderedDoubleSecondSection C σ)
    (complexFibreOriginalOrderedDoubleSecondSection_isSection C σ)

end ArithCoh.Archimedean
