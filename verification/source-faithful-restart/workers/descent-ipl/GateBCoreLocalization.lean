import LocalGateBCoreRestriction

/-!
Gate B1's exact unramified-core localization endpoint. The closing theorem
reduces its existence to ONE explicit ordinary geometric statement: local
inertia acts trivially on actual values of every global core cover. Neither
this inertia statement nor the whole Gate B diagram is assumed true here.
No map named as a source localization is supplied as an input.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.GateBCoreLocalization
open NumberField Iut.Anabelian Pi1.Orbifold CategoryTheory
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open ActualOriginalAllLogDiagramVerticesCoreCovers
open LocalSourceAssemblyOriginalFunctionClosure LocalGateBCoreRestriction

variable (h27 : AffOrbicurve.CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (S : CoreDescent h27 D) (w : Index h27 D)
include h27

/-- The exact missing root-stack base-change consequence, on original objects.
This is a proposition to PROVE from the earlier geometric pullback theorem,
not an accepted new assumption or a claim of successful inertia descent. -/
def InertiaFixesCoreCovers : Prop :=
  ∀ sigma : CurveGalois h27 D w, curveQuotient h27 D w sigma = 1 →
    ∀ (X : Cover h27 D S) (t : Fiber h27 D S X) (x : X.curve.A),
      sigma.val (sourceClosureValue h27 D S w (t.val x)) =
        sourceClosureValue h27 D S w (t.val x)

/-- This is precisely the required local GLOBAL-core map and its original
prequotient square, not a constant-field Galois surrogate. -/
def HasCoreLocalization : Prop :=
  ∃ l : PiEtale h27 D w →* CorePi1 h27 D S,
    Continuous l ∧ l.comp (curveQuotient h27 D w) = prequotientCoreMap h27 D S w

theorem prequotient_eq_one_iff (sigma : CurveGalois h27 D w) :
    prequotientCoreMap h27 D S w sigma = 1 ↔
      ∀ (X : Cover h27 D S) (t : Fiber h27 D S X) (x : X.curve.A),
        sigma.val (sourceClosureValue h27 D S w (t.val x)) =
          sourceClosureValue h27 D S w (t.val x) := by
  constructor
  · intro h X t x
    have hv := prequotientCoreMap_value h27 D S w sigma X t x
    rw [h] at hv
    exact hv.symm
  · intro h
    apply FibreAut.ext
    intro X t
    apply Subtype.ext
    apply AlgHom.ext
    intro x
    apply (sourceClosureValue h27 D S w).injective
    rw [prequotientCoreMap_value]
    exact h X t x

/-- Exact closing criterion for B1. Geometric inertia-fixedness remains the
unproved upstream application; all group/topological descent is constructed. -/
theorem hasCoreLocalization_iff :
    HasCoreLocalization h27 D S w ↔ InertiaFixesCoreCovers h27 D S w := by
  constructor
  · rintro ⟨l, hl, hs⟩ sigma hq
    apply (prequotient_eq_one_iff h27 D S w sigma).mp
    have hv := congrArg (fun f : CurveGalois h27 D w →* CorePi1 h27 D S => f sigma) hs
    change l (curveQuotient h27 D w sigma) = prequotientCoreMap h27 D S w sigma at hv
    have hz : l (curveQuotient h27 D w sigma) = 1 :=
      (congrArg l hq).trans l.map_one
    exact hv.symm.trans hz
  · intro h
    let N := GaloisPi1.kernel
      (Genuine.Hgp (localCurve h27 D w).E (localCurve h27 D w).level
        (localCurve h27 D w).M (localCurve h27 D w).pm)
      (Genuine.SgenC (localCurve h27 D w).E (localCurve h27 D w).level
        (localCurve h27 D w).M)
    have hk : N ≤ (prequotientCoreMap h27 D S w).ker := by
      intro sigma hs
      apply (prequotient_eq_one_iff h27 D S w sigma).mpr
      apply h sigma
      exact (QuotientGroup.eq_one_iff sigma).mpr hs
    let l : PiEtale h27 D w →* CorePi1 h27 D S :=
      QuotientGroup.lift N (prequotientCoreMap h27 D S w) hk
    refine ⟨l, ?_, ?_⟩
    · change Continuous (QuotientGroup.lift N (prequotientCoreMap h27 D S w) hk)
      rw [(QuotientGroup.isQuotientMap_mk N).continuous_iff]
      exact prequotientCoreMap_continuous h27 D S w
    · exact MonoidHom.ext fun _ => rfl

end Iut.SourceFaithful.GateBCoreLocalization
#print axioms Iut.SourceFaithful.GateBCoreLocalization.prequotient_eq_one_iff
#print axioms Iut.SourceFaithful.GateBCoreLocalization.hasCoreLocalization_iff
