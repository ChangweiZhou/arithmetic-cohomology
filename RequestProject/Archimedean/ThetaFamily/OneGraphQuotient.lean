import RequestProject.DRR.Divisor.InsertionSupportedQuotient
import RequestProject.Archimedean.AlgebraicFibres
import RequestProject.RelativeCanonical.GeometricComplexPointFibre

/-!
# The original one-graph quotient and its point specialization

On X times X over Spec C, the diagonal is the actual tautological section
of the second projection. Its original insertion cokernel, pushed to the
parameter X, is canonically E. The comparison preserves the literal cokernel
projection and restriction unit. Its pullback at a complex parameter is
therefore the genuine geometric fibre E[p].

This is one geometric input to roadmap 2D. It is not the theta-line
comparison or global metric descent, and uses no cohomology vanishing.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor

namespace ArithCoh.Archimedean.ThetaFamily

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ))

abbrev oneGraphTotal : Scheme := pullback f f
abbrev oneGraphProjection : oneGraphTotal f ⟶ X := pullback.snd f f
abbrev oneGraphFirst : oneGraphTotal f ⟶ X := pullback.fst f f

/-- The actual diagonal section, with both original projections. -/
def oneGraphSection : X ⟶ oneGraphTotal f :=
  pullback.lift (𝟙 X) (𝟙 X) (by simp)

@[simp] theorem oneGraphSection_first :
    oneGraphSection f ≫ oneGraphFirst f = 𝟙 X := by
  simp [oneGraphSection, oneGraphFirst]

@[simp] theorem oneGraphSection_projection :
    oneGraphSection f ≫ oneGraphProjection f = 𝟙 X := by
  simp [oneGraphSection, oneGraphProjection]

instance oneGraphSection_isClosed [IsSeparated f] :
    IsClosedImmersion (oneGraphSection f) := by
  haveI : IsClosedImmersion (oneGraphSection f ≫ oneGraphProjection f) := by
    rw [oneGraphSection_projection]
    infer_instance
  exact IsClosedImmersion.of_comp (oneGraphSection f) (oneGraphProjection f)

abbrev oneGraphCoefficient (E : X.Modules) : (oneGraphTotal f).Modules :=
  (Scheme.Modules.pullback (oneGraphFirst f)).obj E

/-- The quotient uses the original categorical kernel inclusion. -/
def oneGraphQuotient (E : X.Modules) : X.Modules :=
  (Scheme.Modules.pushforward (oneGraphProjection f)).obj
    (cokernel (insertionSequence (oneGraphSection f) (oneGraphCoefficient f E)).f)

/-- Restriction of the original first-factor coefficient to the diagonal. -/
def oneGraphRestrictionIso (E : X.Modules) :
    (Scheme.Modules.pullback (oneGraphSection f)).obj (oneGraphCoefficient f E) ≅ E :=
  (Scheme.Modules.pullbackComp (oneGraphSection f) (oneGraphFirst f)).app E ≪≫
    (Scheme.Modules.pullbackCongr (oneGraphSection_first f)).app E ≪≫
    (Scheme.Modules.pullbackId X).app E

/-- Pushforward cancellation uses the literal section identity. -/
def oneGraphSupportedCancel (E : X.Modules) :
    (Scheme.Modules.pushforward (oneGraphProjection f)).obj
      (restrictQuot (oneGraphSection f) (oneGraphCoefficient f E)) ≅
    (Scheme.Modules.pullback (oneGraphSection f)).obj (oneGraphCoefficient f E) :=
  (Scheme.Modules.pushforwardComp (oneGraphSection f) (oneGraphProjection f)).app _ ≪≫
    (Scheme.Modules.pushforwardCongr (oneGraphSection_projection f)).app _ ≪≫
    (Scheme.Modules.pushforwardId X).app _

variable [IsSeparated f] (E : X.Modules) (hE : LocallyRankOne E)

/-- Canonical global comparison for the actual one-graph supported quotient. -/
def oneGraphQuotientIso : oneGraphQuotient f E ≅ E :=
  (Scheme.Modules.pushforward (oneGraphProjection f)).mapIso
      (insertionSupportedQuotientIso (oneGraphSection f) (oneGraphCoefficient f E)
        (pullback_locallyRankOne (oneGraphFirst f) E hE)) ≪≫
    oneGraphSupportedCancel f E ≪≫ oneGraphRestrictionIso f E

/-- The comparison preserves the actual quotient projection. No map square
is supplied as an assumption. -/
theorem oneGraphQuotientIso_projection :
    (Scheme.Modules.pushforward (oneGraphProjection f)).map
        (cokernel.π (insertionSequence (oneGraphSection f) (oneGraphCoefficient f E)).f) ≫
      (oneGraphQuotientIso f E hE).hom =
    (Scheme.Modules.pushforward (oneGraphProjection f)).map
        ((Scheme.Modules.pullbackPushforwardAdjunction (oneGraphSection f)).unit.app
          (oneGraphCoefficient f E)) ≫
      (oneGraphSupportedCancel f E).hom ≫ (oneGraphRestrictionIso f E).hom := by
  simp only [oneGraphQuotientIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp,
    insertionSupportedQuotientIso_π]
  simp only [Category.assoc]

/-- Specialization uses the actual sheaf pullback at p, not a selected frame. -/
def oneGraphQuotientPointEquiv (p : Spec (CommRingCat.of ℂ) ⟶ X) :
    GeometricComplexPointFibre (oneGraphQuotient f E) p ≃ₗ[ℂ]
      GeometricComplexPointFibre E p :=
  ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
    ((Scheme.Modules.pullback p).mapIso (oneGraphQuotientIso f E hE))).toLinearEquiv

end ArithCoh.Archimedean.ThetaFamily
