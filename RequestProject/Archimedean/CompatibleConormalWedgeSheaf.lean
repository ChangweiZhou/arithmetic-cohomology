import RequestProject.Archimedean.CompatibleConormalWedgePresheaf
import RequestProject.Reuse.AnthropicModuleExteriorPower

/-! The natural literal wedge comparison sheafifies to the actual determinant
sheaf. The inputs are sectionwise exact maps and a compatible conormal frame;
no determinant-sheaf comparison is assumed. -/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean
universe u
variable (X : Scheme.{u}) (N M Q : X.Modules)
  (f : N.val ⟶ M.val) (g : M.val ⟶ Q.val) (n : ℕ)
  (b : ∀ U : (X.Opens)ᵒᵖ,
    Module.Basis (Fin n) (X.presheaf.obj U) (N.val.obj U))
  (hb : ∀ {U V : (X.Opens)ᵒᵖ} (ρ : U ⟶ V) (i : Fin n),
    N.val.map ρ (b U i) = b V i)
  (hExact : ∀ U, Function.Exact (f.app U).hom (g.app U).hom)
  (hg : ∀ U, Function.Surjective (g.app U).hom)
  (q : ∀ U, Module.Basis (Fin 1) (X.presheaf.obj U) (Q.val.obj U))
  (e : ∀ U, M.val.obj U ≃ₗ[X.presheaf.obj U] (N.val.obj U) × (Q.val.obj U))
  (hf : ∀ U x, e U (f.app U x) = (x, 0))
  (he : ∀ U x, g.app U x = (e U x).2)

 def compatibleConormalWedgeSheafIso : Q ≅ Scheme.Modules.det (n + 1) M :=
  (asIso ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).counit.app Q)).symm ≪≫
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).mapIso
    (compatibleConormalWedgePresheafIso X.presheaf N.val M.val Q.val
      f g n b hb hExact hg q e hf he)

end ArithCoh.Archimedean
