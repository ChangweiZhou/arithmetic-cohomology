module
public import RequestProject.RelativeCanonical.AffinePullback
public import RequestProject.RelativeCanonical.ConormalBaseChange

/-! Actual affine sheaf comparison between pullback of an ideal module and the
ideal-square conormal quotient. The map is induced by tensor/quotient universality. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.RelativeCanonical
variable {B : Type} [CommRing B]

/-- Pulling the actual tilde ideal to Spec(B/I) gives the actual tilde conormal module. -/
def affineIdealPullbackConormalIso (I : Ideal B) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).obj
      (tilde (ModuleCat.of B I)) ≅
    tilde (ModuleCat.of (B ⧸ I) I.Cotangent) :=
  (affineTildePullbackIso (CommRingCat.ofHom (Ideal.Quotient.mk I))).app (ModuleCat.of B I) ≪≫
    (tilde.functor (CommRingCat.of (B ⧸ I))).mapIso
      (quotientTensorConormalEquivOverQuotient I).toModuleIso

end ArithCoh.RelativeCanonical
