import RequestProject.Archimedean.AffineTildePullbackUnit

/-! The canonical affine pullback comparison on literal global sections,
with its scalar-action comparison evaluated explicitly. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct ChangeOfRings
open ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean
universe u
variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

theorem affinePushforwardSectionsNatIso_hom_value (P : (Spec S).Modules)
    (s : Γ((Scheme.Modules.pushforward (Spec.map φ)).obj P, ⊤)) :
    (affinePushforwardSectionsNatIso φ).hom.app P s = s := by
  rfl

end ArithCoh.Archimedean
