import RequestProject.Archimedean.OrderedFamily.OrderedH0ScalarCarrier
import RequestProject.Reuse.AnthropicModuleExteriorPower
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-!
# The actual top exterior of ordered evaluation

The exterior morphism is the existing scheme-module exterior functor applied
to the original evaluation. Its rank is the actual finite global-section rank.
The source free frame is constructed from the actual finite module, tilde, and
pullback of a free sheaf. No evaluation, determinant, rank, or analytic metric
compatibility is supplied. The theta and degree/genus identifications are not
asserted here.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean.OrderedFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The actual ordered evaluation induces its canonical exterior morphism. -/
def orderedEvaluationExterior (r : ℕ) (E : (complexFibre C σ).Modules) :
    Scheme.Modules.det r (orderedEvaluationSource C σ r E) ⟶
      Scheme.Modules.det r (orderedQuotient C σ r E) :=
  (Scheme.Modules.exteriorPower (orderedParameters C σ r).left r).map
    (orderedEvaluation C σ r E)

/-- It is the exterior of the literal restriction/cokernel map. -/
theorem orderedEvaluationExterior_eq_restriction
    (r : ℕ) (E : (complexFibre C σ).Modules) :
    orderedEvaluationExterior C σ r E =
      (Scheme.Modules.exteriorPower (orderedParameters C σ r).left r).map
        ((Scheme.Modules.pullbackPushforwardAdjunction (orderedProjection C σ r)).homEquiv
          (orderedEvaluationSource C σ r E) (orderedCoefficient C σ r E)
          (orderedEvaluationOnTotal C σ r E)) ≫
      (Scheme.Modules.exteriorPower (orderedParameters C σ r).left r).map
        ((Scheme.Modules.pushforward (orderedProjection C σ r)).map
          (cokernel.π (iteratedInclusion (orderedProjection C σ r)
            (orderedCoefficient C σ r E) (orderedSections C σ r)))) := by
  unfold orderedEvaluationExterior
  rw [orderedEvaluation_eq_restriction, Functor.map_comp]

/-- The source really is a globally free sheaf of its actual H0 rank. -/
def orderedEvaluationSourceFreeIso (r : ℕ) (E : (complexFibre C σ).Modules)
    [FiniteDimensional ℂ (orderedH0 C σ E)] :
    orderedEvaluationSource C σ r E ≅
      SheafOfModules.free (R := (orderedParameters C σ r).left.ringCatSheaf)
        (Fin (Module.finrank ℂ (orderedH0 C σ E))) :=
  (Scheme.Modules.pullback (orderedParameters C σ r).hom).mapIso
    ((tilde.functor (CommRingCat.of ℂ)).mapIso
      (Module.finBasis ℂ (orderedH0 C σ E)).repr.toModuleIso ≪≫
      tildeFinsupp (R := CommRingCat.of ℂ) _) ≪≫
    SheafOfModules.pullbackObjFreeIso
      (orderedParameters C σ r).hom.toRingCatSheafHom _

/-- The specialization uses the genuine H0 finrank and the constructed finite
instance for the descended line. -/
def descendedOrderedEvaluationExterior
    (L : C.X.Modules) :
    Scheme.Modules.det (Module.finrank ℂ (orderedH0 C σ (complexLine C σ L)))
      (orderedEvaluationSource C σ (Module.finrank ℂ (orderedH0 C σ (complexLine C σ L)))
        (complexLine C σ L)) ⟶
    Scheme.Modules.det (Module.finrank ℂ (orderedH0 C σ (complexLine C σ L)))
      (orderedQuotient C σ (Module.finrank ℂ (orderedH0 C σ (complexLine C σ L)))
        (complexLine C σ L)) :=
  orderedEvaluationExterior C σ _ _

end ArithCoh.Archimedean.OrderedFamily
