import RequestProject.Archimedean.AffinePushforwardSectionValues

/-! The canonical affine pullback comparison on literal global sections,
with its scalar-action comparison evaluated explicitly. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct ChangeOfRings
open ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean
universe u
variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

private theorem affinePullbackHomEquiv_unit_section (M : ModuleCat.{u} R)
    (P : (Spec S).Modules) (f : (Scheme.Modules.pullback (Spec.map φ)).obj (tilde M) ⟶ P)
    (m : M) :
    (((tilde.adjunction (R := R)).homEquiv M _
      ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).homEquiv _ _ f))) m =
    f.app ⊤ (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app
      (tilde M)).app ⊤ ((tilde.isoTop M).hom m)) := by
  simp only [Adjunction.homEquiv_unit, ModuleCat.comp_apply,
    tilde.adjunction, tilde.toTildeΓNatIso]
  rfl

theorem affineTildePullbackIso_unit_section (M : ModuleCat.{u} R) (m : M) :
    ((affineTildePullbackIso φ).hom.app M).app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app
        (tilde M)).app ⊤ ((tilde.isoTop M).hom m)) =
      (tilde.isoTop ((ModuleCat.extendScalars φ.hom).obj M)).hom
        ((1 : S) ⊗ₜ[R,φ.hom] m) := by
  have h := affineTildePullbackIso_unit_tensor φ M m
  rw [affinePullbackHomEquiv_unit_section,
    affinePushforwardSectionsNatIso_hom_value] at h
  exact h

end ArithCoh.Archimedean
