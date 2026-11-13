import RequestProject.Archimedean.KaehlerAffineTildeComparison
import RequestProject.Reuse.AnthropicKaehlerAffineSections
import Mathlib.AlgebraicGeometry.Modules.Tilde

/-! An actual affine open immersion identifies the sections of its image with
its coordinate ring. Compatibility with the original base morphism proves
this is an algebra isomorphism with the actual structural scalar maps. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
namespace ArithCoh.Archimedean
universe u
variable {k : Type u} [CommRing k] {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of k)) {R : CommRingCat.{u}} [Algebra k R]
  (j : Spec R ⟶ X) [IsOpenImmersion j]

 def affineOpenSectionsRingEquiv : Γ(X, j ''ᵁ ⊤) ≃+* R :=
  ((j.appIso ⊤) ≪≫ Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv

 theorem affineOpenSectionsScalarMap
    (hcomm : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R))) :
    f.constToPresheaf.app (op (j ''ᵁ ⊤)) ≫
      (j.appIso ⊤).hom ≫ (Scheme.ΓSpecIso R).hom =
        CommRingCat.ofHom (algebraMap k R) := by
  change (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
    f.appLE ⊤ (j ''ᵁ ⊤) le_top ≫ (j.appIso ⊤).hom ≫
      (Scheme.ΓSpecIso R).hom = _
  rw [j.appIso_hom', Scheme.Hom.appLE_comp_appLE_assoc]
  have happ (h : (⊤ : (Spec R).Opens) ≤ (j ≫ f) ⁻¹ᵁ ⊤) :
      (j ≫ f).appLE ⊤ ⊤ h = (j ≫ f).appTop := by
    simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
  rw [happ, hcomm, Scheme.ΓSpecIso_naturality]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

 def affineOpenSectionsAlgEquiv
    (hcomm : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R))) :
    letI := f.sectionsAlgebra (j ''ᵁ ⊤)
    Γ(X, j ''ᵁ ⊤) ≃ₐ[k] R := by
  letI := f.sectionsAlgebra (j ''ᵁ ⊤)
  refine { affineOpenSectionsRingEquiv j with commutes' := ?_ }
  intro c
  exact congrArg (fun g => g.hom c) (affineOpenSectionsScalarMap f j hcomm)

end ArithCoh.Archimedean
