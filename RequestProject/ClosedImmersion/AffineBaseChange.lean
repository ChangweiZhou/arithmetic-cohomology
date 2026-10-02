module
public import RequestProject.ClosedImmersion.RestrictionPushforward
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! Actual direct-image comparison on canonical affine Spec charts. -/
@[expose] public section
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace ArithCoh.ClosedImmersion
variable {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
  (L : X.Modules) (U : Y.Opens) (hU : IsAffineOpen U)

/-- The actual affine chart of direct image is the direct image on canonical affine Specs. -/
def affineChartPushforwardIso :
    ((Scheme.Modules.pushforward i).obj L).restrict hU.fromSpec ≅
      (Scheme.Modules.pushforward (Spec.map (i.app U))).obj
        ((L.restrict (i ⁻¹ᵁ U).ι).restrict (hU.preimage i).isoSpec.inv) :=
  (Scheme.Modules.restrictFunctorComp hU.isoSpec.inv U.ι).app
    ((Scheme.Modules.pushforward i).obj L) ≪≫
  (Scheme.Modules.restrictFunctor hU.isoSpec.inv).mapIso
    (restrictPushforwardIso i L U) ≪≫
  restrictPushforwardIsoSquare (i ∣_ U) (Spec.map (i.app U))
    (hU.preimage i).isoSpec hU.isoSpec
    (Scheme.Opens.toSpecΓ_naturality i U).symm (L.restrict (i ⁻¹ᵁ U).ι)

end ArithCoh.ClosedImmersion
