module
public import RequestProject.ClosedImmersion.OpenRestriction

/-! Canonical overlap comparisons for actual local module-sheaf models. -/
@[expose] public section
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace ArithCoh.ClosedImmersion
variable {X : Scheme.{u}} (F : X.Modules)

/-- Restricting an actual local model to a smaller open gives a comparison with the same sheaf. -/
def localModelRestrictionIso {U W : X.Opens} (h : W ≤ U)
    (G : U.toScheme.Modules) (e : F.restrict U.ι ≅ G) :
    F.restrict W.ι ≅ G.restrict (X.homOfLE h) :=
  ((Scheme.Modules.restrictFunctorCongr (X.homOfLE_ι h)).app F).symm ≪≫
    (Scheme.Modules.restrictFunctorComp (X.homOfLE h) U.ι).app F ≪≫
    (Scheme.Modules.restrictFunctor (X.homOfLE h)).mapIso e

/-- Overlap transition of two actual local models is induced by the common restricted sheaf. -/
def localModelOverlapIso {U V W : X.Opens} (hU : W ≤ U) (hV : W ≤ V)
    (G : U.toScheme.Modules) (H : V.toScheme.Modules)
    (eG : F.restrict U.ι ≅ G) (eH : F.restrict V.ι ≅ H) :
    G.restrict (X.homOfLE hU) ≅ H.restrict (X.homOfLE hV) :=
  (localModelRestrictionIso F hU G eG).symm ≪≫ localModelRestrictionIso F hV H eH

/-- Actual overlap maps satisfy the cocycle law on every common refinement. -/
theorem localModelOverlapIso_cocycle {U V Z W : X.Opens}
    (hU : W ≤ U) (hV : W ≤ V) (hZ : W ≤ Z)
    (G : U.toScheme.Modules) (H : V.toScheme.Modules) (K : Z.toScheme.Modules)
    (eG : F.restrict U.ι ≅ G) (eH : F.restrict V.ι ≅ H) (eK : F.restrict Z.ι ≅ K) :
    (localModelOverlapIso F hU hV G H eG eH).hom ≫
      (localModelOverlapIso F hV hZ H K eH eK).hom =
        (localModelOverlapIso F hU hZ G K eG eK).hom := by
  simp [localModelOverlapIso]

end ArithCoh.ClosedImmersion
