import RequestProject.Archimedean.OrderedFamily.ComplexOrderedQuotient
import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Original evaluation into the ordered insertion quotient

The source uses actual global sections of E, with the complex scalar action
from the original structure morphism. Evaluation is constructed from the
tilde-Gamma counit, the original pullback-pushforward adjunction, the actual
fibre-product square, and the literal cokernel projection. No dimension,
cohomology vanishing, supplied evaluation map, or determinant comparison is
assumed. Equal-rank and theta identifications are separate later applications.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean.OrderedFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Actual global sections, with their original complex scalar action. -/
abbrev orderedH0 (E : (complexFibre C σ).Modules) : ModuleCat ℂ :=
  (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).obj ((Scheme.Modules.pushforward (complexFibreMap C σ)).obj E)

/-- The constant family associated to the actual global-section module. -/
abbrev orderedEvaluationSource (r : ℕ) (E : (complexFibre C σ).Modules) :
    (orderedParameters C σ r).left.Modules :=
  (Scheme.Modules.pullback (orderedParameters C σ r).hom).obj (tilde (R := CommRingCat.of ℂ) (orderedH0 C σ E))

/-- The original evaluation of global sections on the complex curve. -/
def originalGlobalEvaluation (E : (complexFibre C σ).Modules) :
    (Scheme.Modules.pullback (complexFibreMap C σ)).obj (tilde (R := CommRingCat.of ℂ) (orderedH0 C σ E)) ⟶ E :=
  (Scheme.Modules.pullback (complexFibreMap C σ)).map
      (Scheme.Modules.fromTildeΓ (R := CommRingCat.of ℂ)
        ((Scheme.Modules.pushforward (complexFibreMap C σ)).obj E)) ≫
    (Scheme.Modules.pullbackPushforwardAdjunction (complexFibreMap C σ)).counit.app E

/-- Pullback of the actual evaluation through the genuine fibre-product square. -/
def orderedEvaluationOnTotal (r : ℕ) (E : (complexFibre C σ).Modules) :
    (Scheme.Modules.pullback (orderedProjection C σ r)).obj
        (orderedEvaluationSource C σ r E) ⟶ orderedCoefficient C σ r E :=
  (Scheme.Modules.pullbackComp (orderedProjection C σ r)
      (orderedParameters C σ r).hom).hom.app (tilde (R := CommRingCat.of ℂ) (orderedH0 C σ E)) ≫
    (Scheme.Modules.pullbackCongr (pullback.condition.symm :
      orderedProjection C σ r ≫ (orderedParameters C σ r).hom =
        pullback.fst (complexFibreMap C σ) (orderedParameters C σ r).hom ≫
          complexFibreMap C σ)).hom.app (tilde (R := CommRingCat.of ℂ) (orderedH0 C σ E)) ≫
    (Scheme.Modules.pullbackComp
      (pullback.fst (complexFibreMap C σ) (orderedParameters C σ r).hom)
      (complexFibreMap C σ)).inv.app (tilde (R := CommRingCat.of ℂ) (orderedH0 C σ E)) ≫
    (Scheme.Modules.pullback
      (pullback.fst (complexFibreMap C σ) (orderedParameters C σ r).hom)).map
        (originalGlobalEvaluation C σ E)

/-- The actual evaluation into the r-fold supported quotient. -/
def orderedEvaluation (r : ℕ) (E : (complexFibre C σ).Modules) :
    orderedEvaluationSource C σ r E ⟶ orderedQuotient C σ r E :=
  (Scheme.Modules.pullbackPushforwardAdjunction (orderedProjection C σ r)).homEquiv
    (orderedEvaluationSource C σ r E)
    (cokernel (iteratedInclusion (orderedProjection C σ r)
      (orderedCoefficient C σ r E) (orderedSections C σ r)))
    (orderedEvaluationOnTotal C σ r E ≫
      cokernel.π (iteratedInclusion (orderedProjection C σ r)
        (orderedCoefficient C σ r E) (orderedSections C σ r)))

/-- The map factors through the literal pushforward of the original cokernel
projection, rather than an arbitrary comparison with a rank-r bundle. -/
theorem orderedEvaluation_eq_restriction (r : ℕ) (E : (complexFibre C σ).Modules) :
    orderedEvaluation C σ r E =
      (Scheme.Modules.pullbackPushforwardAdjunction (orderedProjection C σ r)).homEquiv
        (orderedEvaluationSource C σ r E) (orderedCoefficient C σ r E)
        (orderedEvaluationOnTotal C σ r E) ≫
      (Scheme.Modules.pushforward (orderedProjection C σ r)).map
        (cokernel.π (iteratedInclusion (orderedProjection C σ r)
          (orderedCoefficient C σ r E) (orderedSections C σ r))) :=
  (Scheme.Modules.pullbackPushforwardAdjunction (orderedProjection C σ r)).homEquiv_naturality_right _ _

/-- The adjoint is exactly the original evaluation followed by the original
cokernel projection. This identifies the construction without a supplied square. -/
theorem orderedEvaluation_counit (r : ℕ) (E : (complexFibre C σ).Modules) :
    (Scheme.Modules.pullback (orderedProjection C σ r)).map (orderedEvaluation C σ r E) ≫
      (Scheme.Modules.pullbackPushforwardAdjunction (orderedProjection C σ r)).counit.app
        (cokernel (iteratedInclusion (orderedProjection C σ r)
          (orderedCoefficient C σ r E) (orderedSections C σ r))) =
    orderedEvaluationOnTotal C σ r E ≫
      cokernel.π (iteratedInclusion (orderedProjection C σ r)
        (orderedCoefficient C σ r E) (orderedSections C σ r)) :=
  (Scheme.Modules.pullbackPushforwardAdjunction (orderedProjection C σ r)).homEquiv
    (orderedEvaluationSource C σ r E)
    (cokernel (iteratedInclusion (orderedProjection C σ r)
      (orderedCoefficient C σ r E) (orderedSections C σ r))) |>.symm_apply_apply _

end ArithCoh.Archimedean.OrderedFamily
