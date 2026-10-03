module
public import RequestProject.RelativeCanonical.AffineConormalComparison
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The affine conormal comparison for an actual surjective ring map. The
quotient-ring identification is the first isomorphism theorem for that same map. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.RelativeCanonical
variable {B A : CommRingCat.{0}} (φ : B ⟶ A) (hφ : Function.Surjective φ.hom)

abbrev affineQuotientEquiv : (B ⧸ RingHom.ker φ.hom) ≃+* A :=
  RingHom.quotientKerEquivOfSurjective hφ

lemma affineQuotient_factor :
    CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker φ.hom)) ≫
      CommRingCat.ofHom (affineQuotientEquiv φ hφ).toRingHom = φ := by
  ext x
  exact RingHom.quotientKerEquivOfSurjective_apply_mk hφ x

lemma affineQuotient_spec_factor :
    Spec.map φ = Spec.map (CommRingCat.ofHom (affineQuotientEquiv φ hφ).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker φ.hom))) := by
  rw [← Spec.map_comp, affineQuotient_factor]

/-- The actual affine pullback ideal is the actual conormal quotient transported to Spec A. -/
def affineSourceConormalIso :
    (Scheme.Modules.pullback (Spec.map φ)).obj
      (tilde (ModuleCat.of B (RingHom.ker φ.hom))) ≅
    (Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (affineQuotientEquiv φ hφ).toRingHom))).obj
      (tilde (ModuleCat.of (B ⧸ RingHom.ker φ.hom) (RingHom.ker φ.hom).Cotangent)) :=
  (Scheme.Modules.pullbackCongr (affineQuotient_spec_factor φ hφ)).app _ ≪≫
    (Scheme.Modules.pullbackComp _ _).symm.app _ ≪≫
    (Scheme.Modules.pullback _).mapIso (affineIdealPullbackConormalIso (RingHom.ker φ.hom))

end ArithCoh.RelativeCanonical
