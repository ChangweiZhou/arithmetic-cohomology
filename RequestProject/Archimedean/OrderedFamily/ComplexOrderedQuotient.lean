import RequestProject.Archimedean.OrderedFamily.IteratedSectionQuotient
import RequestProject.Archimedean.AlgebraicFibres
import RequestProject.SheafCohomology.AbelianSheafExt

/-!
# The actual ordered universal insertion quotient has rank r

The parameter scheme is the genuine r-fold fibre product of the complex
curve. The coefficient is the actual pullback of E, and the quotient is
formed from the literal composite of its r adjunction-kernel inclusions.
The rank theorem includes all collision loci and has no finite-dimensional
cohomology, acyclicity, determinant, or supplied Cartier assumptions.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh

namespace ArithCoh.Archimedean.OrderedFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The actual ordered parameter scheme X_C^r over Spec C. -/
def orderedParameters : ℕ → Over (Spec (CommRingCat.of ℂ))
  | 0 => Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))
  | r + 1 => Over.mk
      (pullback.fst (complexFibreMap C σ) (orderedParameters r).hom ≫
        complexFibreMap C σ)

/-- The original coordinate projections to the complex curve. -/
def orderedParameterPoint :
    (r : ℕ) → Fin r → ((orderedParameters C σ r).left ⟶ complexFibre C σ)
  | 0 => Fin.elim0
  | r + 1 => Fin.cases
      (pullback.fst (complexFibreMap C σ) (orderedParameters C σ r).hom)
      (fun i => pullback.snd (complexFibreMap C σ) (orderedParameters C σ r).hom ≫
        orderedParameterPoint r i)

theorem orderedParameterPoint_over :
    ∀ (r : ℕ) (i : Fin r),
      orderedParameterPoint C σ r i ≫ complexFibreMap C σ =
        (orderedParameters C σ r).hom
  | 0, i => Fin.elim0 i
  | r + 1, i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · change
          (pullback.snd (complexFibreMap C σ) (orderedParameters C σ r).hom ≫
            orderedParameterPoint C σ r j) ≫ complexFibreMap C σ =
          pullback.fst (complexFibreMap C σ) (orderedParameters C σ r).hom ≫
            complexFibreMap C σ
        rw [Category.assoc, orderedParameterPoint_over r j]
        exact pullback.condition.symm

abbrev orderedTotal (r : ℕ) : Scheme :=
  pullback (complexFibreMap C σ) (orderedParameters C σ r).hom

abbrev orderedProjection (r : ℕ) : orderedTotal C σ r ⟶ (orderedParameters C σ r).left :=
  pullback.snd (complexFibreMap C σ) (orderedParameters C σ r).hom

/-- The actual tautological graph sections; no off-diagonal restriction. -/
def orderedSections (r : ℕ) : List (FamilySection (orderedProjection C σ r)) :=
  List.ofFn (fun i : Fin r =>
    ⟨graphOver (complexFibreMap C σ) (orderedParameterPoint C σ r i)
      (orderedParameterPoint_over C σ r i),
      graphOver_snd (complexFibreMap C σ) (orderedParameterPoint C σ r i)
        (orderedParameterPoint_over C σ r i)⟩)

@[simp] theorem orderedSections_length (r : ℕ) : (orderedSections C σ r).length = r := by
  simp [orderedSections]

/-- The actual family coefficient, pulled back from the original E. -/
abbrev orderedCoefficient (r : ℕ) (E : (complexFibre C σ).Modules) :
    (orderedTotal C σ r).Modules :=
  (Scheme.Modules.pullback
    (pullback.fst (complexFibreMap C σ) (orderedParameters C σ r).hom)).obj E

/-- The actual supported quotient on the genuine parameter scheme. -/
def orderedQuotient (r : ℕ) (E : (complexFibre C σ).Modules) :
    (orderedParameters C σ r).left.Modules :=
  iteratedSupportedQuotient (orderedProjection C σ r) (orderedCoefficient C σ r E)
    (orderedSections C σ r)

/-- Local freeness of rank r on every point of the full ordered parameter
scheme. In particular this includes repeated and colliding points. -/
theorem orderedQuotient_locallyRank
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (r : ℕ) (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E) :
    ∀ x : (orderedParameters C σ r).left,
      ∃ U : (orderedParameters C σ r).left.Opens, x ∈ U ∧
        Nonempty (ModuleRankFrameOn (orderedQuotient C σ r E) U r) := by
  letI : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 (orderedProjection C σ r) :=
    MorphismProperty.pullback_snd _ _ (inferInstance :
      SmoothOfRelativeDimension 1 (complexFibreMap C σ))
  have hL : LocallyRankOne (orderedCoefficient C σ r E) :=
    pullback_locallyRankOne _ E hE
  simpa only [orderedSections_length] using
    iteratedSupportedQuotient_locallyRank (orderedProjection C σ r)
      (orderedCoefficient C σ r E) hL (orderedSections C σ r)

end ArithCoh.Archimedean.OrderedFamily
