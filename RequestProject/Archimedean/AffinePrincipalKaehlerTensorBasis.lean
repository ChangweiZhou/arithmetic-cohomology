import RequestProject.Archimedean.AffinePointRestriction
import RequestProject.Reuse.AnthropicKaehlerSmoothBasis
import Mathlib.RingTheory.Etale.Kaehler
import RequestProject.Archimedean.AffineKaehlerCoordinateFrame

/-! Smoothness gives a principal affine neighborhood of any original scheme
point on which the actual scalar extension of the original Kähler module
has a rank-one basis. The comparison is the canonical localization map. -/

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped TensorProduct
namespace ArithCoh.Archimedean

 theorem exists_affine_principalKaehlerTensorBasis
    {X : Scheme} (f : X ⟶ Spec (CommRingCat.of ℂ))
    (hSmooth : SmoothOfRelativeDimension 1 f)
    (U : X.Opens) (hU : IsAffineOpen U) (x : X) (hx : x ∈ U) :
    letI := affineSectionAlgebra f U
    ∃ a : Γ(X, U), x ∈ X.basicOpen a ∧
      letI : Algebra Γ(X, U) Γ(X, X.basicOpen a) :=
        (affineSectionRestriction (X.basicOpen_le a)).hom.toAlgebra
      Nonempty (Module.Basis (Fin 1) Γ(X, X.basicOpen a)
        (Γ(X, X.basicOpen a) ⊗[Γ(X, U)] KaehlerDifferential ℂ Γ(X, U))) := by
  letI := affineSectionAlgebra f U
  letI : SmoothOfRelativeDimension 1 f := hSmooth
  obtain ⟨V, hxV, e, hV⟩ :=
    Scheme.Hom.exists_basis_kaehler_of_isAffineOpen_of_smoothOfRelativeDimension f 1 x
  obtain ⟨a, haV, hxa⟩ := hU.exists_basicOpen_le ⟨x, hxV⟩ hx
  refine ⟨a, hxa, ?_⟩
  let W : X.Opens := X.basicOpen a
  have hW : IsAffineOpen W := hU.basicOpen a
  letI := affineSectionAlgebra f W
  letI : Algebra Γ(X, U) Γ(X, W) :=
    (affineSectionRestriction (X.basicOpen_le a)).hom.toAlgebra
  letI : IsScalarTower ℂ Γ(X, U) Γ(X, W) :=
    IsScalarTower.of_algebraMap_eq fun t =>
      (congrArg (fun g => g.hom t)
        (affineSectionScalarMap_restrict f (X.basicOpen_le a))).symm
  letI : IsLocalization.Away a Γ(X, W) := hU.isLocalization_basicOpen a
  letI : Algebra.FormallyEtale Γ(X, U) Γ(X, W) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers a)
  obtain ⟨b, _⟩ := hV W haV hW
  let τ : KaehlerDifferential ℂ Γ(X, W) ≃ₗ[Γ(X, W)]
      ((Scheme.Modules.presheaf f.kaehler).obj (Opposite.op W)) :=
    LinearEquiv.ofBijective (f.kaehlerToSectionsₗ W)
      (Scheme.Hom.kaehlerToSections_bijective_of_isAffineOpen f hW)
  let κ := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ Γ(X, U) Γ(X, W)
  exact ⟨(b.map τ.symm).map κ.symm⟩

end ArithCoh.Archimedean
