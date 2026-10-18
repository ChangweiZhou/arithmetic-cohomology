import RequestProject.RelativeCanonical.AffinePullback

/-! The reused affine tilde/pullback isomorphism respects the actual
adjunction units. Under the tilde section comparison, the scalar-extension
unit is the literal map sending a section `m` to `1 ⊗ m`. -/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace ArithCoh.RelativeCanonical

universe u
variable {B A : CommRingCat.{u}} (φ : B ⟶ A) (M : ModuleCat.{u} B)

/-- The actual sheaf-pullback adjunction, with its right adjoint expressed
using the actual affine pushforward section comparison. -/
def affineTildePullbackSourceAdjunction :
    tilde.functor B ⋙ Scheme.Modules.pullback (Spec.map φ) ⊣
      moduleSpecΓFunctor (R := A) ⋙ ModuleCat.restrictScalars φ.hom :=
  ((tilde.adjunction (R := B)).comp
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))).ofNatIsoRight
      (affinePushforwardSectionsNatIso φ)

/-- The scalar-extension and tilde adjunction used by the same comparison. -/
def affineTildePullbackTargetAdjunction :
    ModuleCat.extendScalars φ.hom ⋙ tilde.functor A ⊣
      moduleSpecΓFunctor (R := A) ⋙ ModuleCat.restrictScalars φ.hom :=
  (ModuleCat.extendRestrictScalarsAdj φ.hom).comp (tilde.adjunction (R := A))

/-- The mate of the actual affine comparison is the actual scalar-extension
and tilde unit, by the defining uniqueness of left adjoints. -/
theorem affineTildePullbackIso_homEquiv :
    (affineTildePullbackSourceAdjunction φ).homEquiv M
        (tilde ((ModuleCat.extendScalars φ.hom).obj M))
          ((affineTildePullbackIso φ).hom.app M) =
      (affineTildePullbackTargetAdjunction φ).unit.app M :=
  Adjunction.homEquiv_leftAdjointUniq_hom_app
    (affineTildePullbackSourceAdjunction φ) (affineTildePullbackTargetAdjunction φ) M

/-- The same normalization as an equality of section-module morphisms. -/
theorem affineTildePullbackIso_unit :
    (affineTildePullbackSourceAdjunction φ).unit.app M ≫
      (moduleSpecΓFunctor (R := A) ⋙ ModuleCat.restrictScalars φ.hom).map
        ((affineTildePullbackIso φ).hom.app M) =
      (affineTildePullbackTargetAdjunction φ).unit.app M :=
  Adjunction.unit_leftAdjointUniq_hom_app
    (affineTildePullbackSourceAdjunction φ) (affineTildePullbackTargetAdjunction φ) M

end ArithCoh.RelativeCanonical
