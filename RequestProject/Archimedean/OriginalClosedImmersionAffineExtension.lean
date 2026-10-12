import RequestProject.Reuse.AnthropicKaehlerPullback
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.Extension.Cotangent.Basic

/-! The algebra extension attached to the original structural map on an
affine chart. Its surjectivity comes from the closed immersion itself. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open AnthropicKaehlerPullback
namespace ArithCoh.Archimedean
universe u
variable {k : Type u} [CommRing k] {X Y : Scheme.{u}}
  (gY : Y ⟶ Spec (CommRingCat.of k))
  (gX : X ⟶ Spec (CommRingCat.of k)) (i : X ⟶ Y)
  (hi : i ≫ gY = gX)

def originalImmersionSectionAlgHom (U : Y.Opens) :
    letI := gY.sectionsAlgebra U
    letI := gX.sectionsAlgebra (i ⁻¹ᵁ U)
    Γ(Y, U) →ₐ[k] Γ(X, i ⁻¹ᵁ U) := by
  letI := gY.sectionsAlgebra U
  letI := gX.sectionsAlgebra (i ⁻¹ᵁ U)
  refine { (i.app U).hom with commutes' := ?_ }
  intro a
  have h : i ≫ gY = gX ≫ Spec.map (CommRingCat.ofHom (algebraMap k k)) := by
    simpa using hi
  exact OmegaPull.fac_apply gY gX i h U a

theorem originalImmersionSectionAlgHom_apply (U : Y.Opens) (a : Γ(Y, U)) :
    originalImmersionSectionAlgHom gY gX i hi U a = i.app U a := rfl

def originalClosedImmersionAffineExtension [IsClosedImmersion i]
    (U : Y.Opens) (hU : IsAffineOpen U) :
    letI := gY.sectionsAlgebra U
    letI := gX.sectionsAlgebra (i ⁻¹ᵁ U)
    Algebra.Extension.{u} k Γ(X, i ⁻¹ᵁ U) := by
  letI := gY.sectionsAlgebra U
  letI := gX.sectionsAlgebra (i ⁻¹ᵁ U)
  exact Algebra.Extension.ofSurjective (originalImmersionSectionAlgHom gY gX i hi U)
    (i.app_surjective U hU)

theorem originalClosedImmersionAffineExtension_ker [IsClosedImmersion i]
    (U : Y.Opens) (hU : IsAffineOpen U) :
    letI := gY.sectionsAlgebra U
    letI := gX.sectionsAlgebra (i ⁻¹ᵁ U)
    (originalClosedImmersionAffineExtension gY gX i hi U hU).ker =
      RingHom.ker (i.app U).hom := rfl

end ArithCoh.Archimedean
