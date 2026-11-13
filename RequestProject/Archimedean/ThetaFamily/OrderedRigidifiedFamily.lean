import RequestProject.Archimedean.ThetaFamily.FamilyRigidification
import RequestProject.Archimedean.OrderedFamily.ComplexOrderedQuotient

/-! The actual ordered graph family, rigidified at an actual complex point.
All collision loci are retained. No cohomological finiteness, vanishing,
degree, Picard representability or determinant-neutrality hypothesis is used. -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.OrderedFamily

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (r : ℕ)
  (p : ComplexRationalPoint C σ)

/-- The literal constant base-point section on the ordered parameter scheme. -/
def orderedBasePointSection : (orderedParameters C σ r).left ⟶ orderedTotal C σ r :=
  graphOver (complexFibreMap C σ) ((orderedParameters C σ r).hom ≫ p.val)
    (by rw [Category.assoc, p.property]; exact Category.comp_id _)

theorem orderedBasePointSection_projection :
    orderedBasePointSection C σ r p ≫ orderedProjection C σ r =
      𝟙 (orderedParameters C σ r).left :=
  graphOver_snd _ _ _

/-- The already constructed literal family E minus the ordered graph sum. -/
abbrev orderedLineFamily (E : (complexFibre C σ).Modules) :
    (orderedTotal C σ r).Modules :=
  iteratedKernel (orderedProjection C σ r) (orderedCoefficient C σ r E)
    (orderedSections C σ r)

theorem orderedLineFamily_locallyRankOne
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E) :
    LocallyRankOne (orderedLineFamily C σ r E) := by
  letI : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 (orderedProjection C σ r) :=
    MorphismProperty.pullback_snd _ _ (inferInstance :
      SmoothOfRelativeDimension 1 (complexFibreMap C σ))
  exact iteratedKernel_locallyRankOne (orderedProjection C σ r)
    (orderedCoefficient C σ r E) (pullback_locallyRankOne _ E hE)
    (orderedSections C σ r)

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E)

/-- A normalized actual ordered family, with its base factor retained. -/
def orderedRigidifiedFamily : (orderedTotal C σ r).Modules :=
  rigidifiedFamily (orderedProjection C σ r) (orderedBasePointSection C σ r p)
    (orderedLineFamily C σ r E) (orderedLineFamily_locallyRankOne C σ r hSmooth E hE)

theorem orderedRigidifiedFamily_locallyRankOne :
    LocallyRankOne (orderedRigidifiedFamily C σ r p hSmooth E hE) :=
  rigidifiedFamily_locallyRankOne _ _ _ _

/-- The constructed base-point trivialization of the genuine ordered family. -/
def orderedRigidifiedFamily_trivialization :
    (Scheme.Modules.pullback (orderedBasePointSection C σ r p)).obj
      (orderedRigidifiedFamily C σ r p hSmooth E hE) ≅
        SheafOfModules.unit (orderedParameters C σ r).left.ringCatSheaf :=
  rigidifiedFamily_trivialization _ _ (orderedBasePointSection_projection C σ r p) _ _

end ArithCoh.Archimedean.ThetaFamily
