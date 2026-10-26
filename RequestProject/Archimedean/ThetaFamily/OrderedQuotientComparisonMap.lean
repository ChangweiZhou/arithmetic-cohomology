import RequestProject.RelativeCanonical.ModuleSquareComparison
import RequestProject.Archimedean.ThetaFamily.OrderedParameterFibre

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# The canonical comparison map on the actual ordered parameter fibre

SOURCE ONLY: this file has not been compiled or accepted.

The square, family, whole-curve fibre map, and original iterated quotient
are the accepted objects. This owner constructs only the canonical map,
its adjoint normalization, and naturality, including both literal arrows
of a cokernel filtration on this FIXED ordered total space.

No map below is asserted invertible. No exactness after point pullback,
flatness, comparison with the literal specialized insertion quotient,
cohomology comparison, or vanishing theorem is claimed.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.Archimedean.OrderedFamily

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (r : ℕ)
  (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ r).left)
  (hb : b ≫ (orderedParameters C σ r).hom = 𝟙 _)

/-- The generic mate specialized to the original ordered projection square.
It is defined for every sheaf on the fixed original total space. -/
def orderedModuleComparison :
    Scheme.Modules.pushforward (orderedProjection C σ r) ⋙ Scheme.Modules.pullback b ⟶
      Scheme.Modules.pullback (orderedFibreMap C σ r b hb) ⋙
        Scheme.Modules.pushforward (complexFibreMap C σ) :=
  moduleSquareComparison (orderedFibreMap C σ r b hb) (orderedProjection C σ r)
    (complexFibreMap C σ) b (orderedFibreMap_projection C σ r b hb)

/-- Naturality in the actual module on the original ordered total space. -/
@[reassoc]
theorem orderedModuleComparison_naturality
    {F G : (orderedTotal C σ r).Modules} (a : F ⟶ G) :
    (Scheme.Modules.pullback b).map
        ((Scheme.Modules.pushforward (orderedProjection C σ r)).map a) ≫
        (orderedModuleComparison C σ r b hb).app G =
      (orderedModuleComparison C σ r b hb).app F ≫
        (Scheme.Modules.pushforward (complexFibreMap C σ)).map
          ((Scheme.Modules.pullback (orderedFibreMap C σ r b hb)).map a) :=
  (orderedModuleComparison C σ r b hb).naturality a

/-- The original adjunction normalization, with the actual ordered-square
equality and every composition/congruence map displayed. -/
theorem orderedModuleComparison_counit (F : (orderedTotal C σ r).Modules) :
    (Scheme.Modules.pullback (complexFibreMap C σ)).map
        ((orderedModuleComparison C σ r b hb).app F) ≫
        (Scheme.Modules.pullbackPushforwardAdjunction (complexFibreMap C σ)).counit.app
          ((Scheme.Modules.pullback (orderedFibreMap C σ r b hb)).obj F) =
      (Scheme.Modules.pullbackComp (complexFibreMap C σ) b).hom.app
          ((Scheme.Modules.pushforward (orderedProjection C σ r)).obj F) ≫
        (Scheme.Modules.pullbackCongr
          (orderedFibreMap_projection C σ r b hb).symm).hom.app
          ((Scheme.Modules.pushforward (orderedProjection C σ r)).obj F) ≫
        (Scheme.Modules.pullbackComp
          (orderedFibreMap C σ r b hb) (orderedProjection C σ r)).inv.app
          ((Scheme.Modules.pushforward (orderedProjection C σ r)).obj F) ≫
        (Scheme.Modules.pullback (orderedFibreMap C σ r b hb)).map
          ((Scheme.Modules.pullbackPushforwardAdjunction
            (orderedProjection C σ r)).counit.app F) :=
  moduleSquareComparison_counit_expanded
    (orderedFibreMap C σ r b hb) (orderedProjection C σ r)
    (complexFibreMap C σ) b (orderedFibreMap_projection C σ r b hb) F

/-- The literal total-space cokernel whose pushforward defines orderedQuotient. -/
abbrev orderedTotalInsertionQuotient (E : (complexFibre C σ).Modules) :
    (orderedTotal C σ r).Modules :=
  cokernel (iteratedInclusion (orderedProjection C σ r)
    (orderedCoefficient C σ r E) (orderedSections C σ r))

/-- The actual ordered-quotient comparison, with the original pushed quotient
as its source. This is a morphism only, with no supplied comparison. -/
def orderedQuotientComparisonMap (E : (complexFibre C σ).Modules) :
    (Scheme.Modules.pullback b).obj (orderedQuotient C σ r E) ⟶
      (Scheme.Modules.pushforward (complexFibreMap C σ)).obj
        ((Scheme.Modules.pullback (orderedFibreMap C σ r b hb)).obj
          (orderedTotalInsertionQuotient C σ r E)) :=
  (orderedModuleComparison C σ r b hb).app (orderedTotalInsertionQuotient C σ r E)

/-- The quotient comparison is exactly the component on the original cokernel. -/
theorem orderedQuotientComparisonMap_eq_component (E : (complexFibre C σ).Modules) :
    orderedQuotientComparisonMap C σ r b hb E =
      (orderedModuleComparison C σ r b hb).app
        (cokernel (iteratedInclusion (orderedProjection C σ r)
          (orderedCoefficient C σ r E) (orderedSections C σ r))) := rfl

/-- Adjoint normalization on the literal original ordered insertion quotient. -/
theorem orderedQuotientComparisonMap_counit (E : (complexFibre C σ).Modules) :
    (Scheme.Modules.pullback (complexFibreMap C σ)).map
        (orderedQuotientComparisonMap C σ r b hb E) ≫
        (Scheme.Modules.pullbackPushforwardAdjunction (complexFibreMap C σ)).counit.app
          ((Scheme.Modules.pullback (orderedFibreMap C σ r b hb)).obj
            (orderedTotalInsertionQuotient C σ r E)) =
      (moduleSquarePullbackIso (orderedFibreMap C σ r b hb) (orderedProjection C σ r)
        (complexFibreMap C σ) b (orderedFibreMap_projection C σ r b hb)).hom.app
          ((Scheme.Modules.pushforward (orderedProjection C σ r)).obj
            (orderedTotalInsertionQuotient C σ r E)) ≫
        (Scheme.Modules.pullback (orderedFibreMap C σ r b hb)).map
          ((Scheme.Modules.pullbackPushforwardAdjunction (orderedProjection C σ r)).counit.app
            (orderedTotalInsertionQuotient C σ r E)) :=
  moduleSquareComparison_counit
    (orderedFibreMap C σ r b hb) (orderedProjection C σ r)
    (complexFibreMap C σ) b (orderedFibreMap_projection C σ r b hb)
    (orderedTotalInsertionQuotient C σ r E)

section Filtration

variable {L M N : (orderedTotal C σ r).Modules} (u : L ⟶ M) (v : M ⟶ N)

/-- Naturality for the first ACTUAL cokernel-filtration arrow. Set u to the
original next insertion and v to the original remaining-tail inclusion. -/
theorem orderedModuleComparison_cokernelFiltration_first :
    (Scheme.Modules.pullback b).map
        ((Scheme.Modules.pushforward (orderedProjection C σ r)).map
          (cokernelFiltration u v).f) ≫
        (orderedModuleComparison C σ r b hb).app (cokernelFiltration u v).X₂ =
      (orderedModuleComparison C σ r b hb).app (cokernelFiltration u v).X₁ ≫
        (Scheme.Modules.pushforward (complexFibreMap C σ)).map
          ((Scheme.Modules.pullback (orderedFibreMap C σ r b hb)).map
            (cokernelFiltration u v).f) :=
  orderedModuleComparison_naturality C σ r b hb (cokernelFiltration u v).f

/-- Naturality for the second ACTUAL cokernel-filtration arrow, on the same
fixed ordered total space and with the same canonical comparison components. -/
theorem orderedModuleComparison_cokernelFiltration_second :
    (Scheme.Modules.pullback b).map
        ((Scheme.Modules.pushforward (orderedProjection C σ r)).map
          (cokernelFiltration u v).g) ≫
        (orderedModuleComparison C σ r b hb).app (cokernelFiltration u v).X₃ =
      (orderedModuleComparison C σ r b hb).app (cokernelFiltration u v).X₂ ≫
        (Scheme.Modules.pushforward (complexFibreMap C σ)).map
          ((Scheme.Modules.pullback (orderedFibreMap C σ r b hb)).map
            (cokernelFiltration u v).g) :=
  orderedModuleComparison_naturality C σ r b hb (cokernelFiltration u v).g

end Filtration
end ArithCoh.Archimedean.ThetaFamily
