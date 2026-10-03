module

public import RequestProject.RelativeCanonical.AffinePullback

/-!
# Actual affine pullback and extension of scalars on sections

The comparison is composed from the existing canonical tilde adjunction and
the checked affine pullback comparison. No arbitrary module isomorphism or
cohomology comparison is supplied as input. Compatibility across different
affine open charts and the resulting full Čech base-change map are separate
steps.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory
open ArithCoh.RelativeCanonical

namespace ArithCoh.SerreLambda

universe u

variable {B A : CommRingCat.{u}} (φ : B ⟶ A)
  (F : (Spec B).Modules) [F.IsQuasicoherent]

/-- Sections of the actual affine pullback are the actual scalar extension
of the original section module. -/
def affinePullbackSectionsIso :
    (moduleSpecΓFunctor (R := A)).obj ((Scheme.Modules.pullback (Spec.map φ)).obj F) ≅
      (ModuleCat.extendScalars φ.hom).obj ((moduleSpecΓFunctor (R := B)).obj F) :=
  (moduleSpecΓFunctor (R := A)).mapIso
    ((Scheme.Modules.pullback (Spec.map φ)).mapIso (asIso F.fromTildeΓ).symm ≪≫
      (affineTildePullbackIso φ).app ((moduleSpecΓFunctor (R := B)).obj F)) ≪≫
    (tilde.toTildeΓNatIso (R := A)).symm.app
      ((ModuleCat.extendScalars φ.hom).obj ((moduleSpecΓFunctor (R := B)).obj F))

end ArithCoh.SerreLambda
