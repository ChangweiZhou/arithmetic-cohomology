module
public import RequestProject.ClosedImmersion.AffinePushforward
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Adjunction.Unique

/-! Affine pullback/extension-of-scalars comparison through the actual tilde
adjunction. The comparison is induced by the actual map on structure sheaves. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
namespace ArithCoh.RelativeCanonical
universe u
variable {B A : CommRingCat.{u}} (φ : B ⟶ A)

/-- The section comparison is natural in the actual module sheaf. -/
def affinePushforwardSectionsNatIso :
    Scheme.Modules.pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor (R := B) ≅
      moduleSpecΓFunctor (R := A) ⋙ ModuleCat.restrictScalars φ.hom :=
  NatIso.ofComponents (ArithCoh.ClosedImmersion.affinePushforwardSectionsIso φ) (by
    intro G H f
    ext x
    rfl)

/-- Actual sheaf pullback agrees canonically with extension of scalars on tilde modules. -/
def affineTildePullbackIso :
    tilde.functor B ⋙ Scheme.Modules.pullback (Spec.map φ) ≅
      ModuleCat.extendScalars φ.hom ⋙ tilde.functor A :=
  (((tilde.adjunction (R := B)).comp
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))).ofNatIsoRight
        (affinePushforwardSectionsNatIso φ)).leftAdjointUniq
    ((ModuleCat.extendRestrictScalarsAdj φ.hom).comp (tilde.adjunction (R := A)))

end ArithCoh.RelativeCanonical
