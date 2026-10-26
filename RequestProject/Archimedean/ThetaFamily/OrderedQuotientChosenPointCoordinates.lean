import RequestProject.Archimedean.ThetaFamily.OrderedQuotientPointCoordinates
import RequestProject.Archimedean.ThetaFamily.OrderedDeterminantLineCarrier

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# Constructed point coordinates of the original ordered quotient

The frame is the actual all-locus rank frame already used by the ordered
quotient determinant carrier. The original point factors through its chart
because Spec C has one point. No frame or factorization is an external input.

This is a source candidate for coordinates of Gamma of the actual point
pullback. The comparison with the specialized supported quotient on the
curve, evaluated determinant transitions, and relative cohomology remain
separate obligations.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.OrderedFamily

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (r : ℕ) (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E)
  (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ r).left)

/-- The same chart as the determinant carrier at the original point image. -/
def orderedQuotientPointFrameOpen : (orderedParameters C σ r).left.Opens :=
  orderedQuotientFrameOpen C σ hSmooth r E hE
    (b (default : Spec (CommRingCat.of ℂ)))

private theorem orderedQuotientPoint_range :
    Set.range b ⊆ Set.range (orderedQuotientPointFrameOpen C σ hSmooth r E hE b).ι := by
  rintro _ ⟨x, rfl⟩
  refine ⟨⟨b x, ?_⟩, rfl⟩
  simpa only [Subsingleton.elim x (default : Spec (CommRingCat.of ℂ))] using
    mem_orderedQuotientFrameOpen C σ hSmooth r E hE
      (b (default : Spec (CommRingCat.of ℂ)))

/-- Factor the actual parameter point through the constructed frame chart. -/
def orderedQuotientPointOnFrame :
    Spec (CommRingCat.of ℂ) ⟶
      (orderedQuotientPointFrameOpen C σ hSmooth r E hE b).toScheme :=
  IsOpenImmersion.lift (orderedQuotientPointFrameOpen C σ hSmooth r E hE b).ι
    b (orderedQuotientPoint_range C σ hSmooth r E hE b)

theorem orderedQuotientPointOnFrame_fac :
    orderedQuotientPointOnFrame C σ hSmooth r E hE b ≫
      (orderedQuotientPointFrameOpen C σ hSmooth r E hE b).ι = b := by
  dsimp [orderedQuotientPointOnFrame]
  apply IsOpenImmersion.lift_fac

/-- Coordinates on the original geometric fibre, with its frame constructed
internally from actual smoothness and the original line's local rank one. -/
def orderedQuotientActualPointCoordinates :
    orderedQuotientGeometricPointFibre C σ r E b ≃ₗ[ℂ] (Fin r → ℂ) :=
  orderedQuotientPointCoordinates C σ r E b
    (orderedQuotientPointFrameOpen C σ hSmooth r E hE b)
    (orderedQuotientPointOnFrame C σ hSmooth r E hE b)
    (orderedQuotientPointOnFrame_fac C σ hSmooth r E hE b)
    (orderedQuotientRankFrame C σ hSmooth r E hE
      (b (default : Spec (CommRingCat.of ℂ))))

/-- The same construction trivializes the actual pulled quotient sheaf. -/
def orderedQuotientActualPointFreeIso :
    (Scheme.Modules.pullback b).obj (orderedQuotient C σ r E) ≅
      SheafOfModules.free (R := (Spec (CommRingCat.of ℂ)).ringCatSheaf) (Fin r) :=
  orderedQuotientPointPullbackFreeIso C σ r E b
    (orderedQuotientPointFrameOpen C σ hSmooth r E hE b)
    (orderedQuotientPointOnFrame C σ hSmooth r E hE b)
    (orderedQuotientPointOnFrame_fac C σ hSmooth r E hE b)
    (orderedQuotientRankFrame C σ hSmooth r E hE
      (b (default : Spec (CommRingCat.of ℂ))))

end ArithCoh.Archimedean.ThetaFamily
