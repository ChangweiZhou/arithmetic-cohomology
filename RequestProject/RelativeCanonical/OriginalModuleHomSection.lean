import RequestProject.Vasiu.ModuleLocalHom

/-! A genuine sheaf morphism gives a section of the canonical local-Hom sheaf.
For a Cartier ideal inclusion this is the original canonical section of O(D),
rather than a vector chosen by its scalar coordinate. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
namespace ArithCoh.RelativeCanonical
variable {X : Scheme.{0}} {F N : X.Modules}

/-- Restrict the original sheaf morphism to all subopens of the given open. -/
def originalModuleHomSection (φ : F ⟶ N) (U : X.Opens) : Γ(localHom F N, U) :=
  ⟨Functor.whiskerLeft (Over.forget U).op (Scheme.Modules.Hom.mapPresheaf φ),
    fun V a s => φ.app_smul a s⟩

/-- Literal evaluation recovers the original sheaf-map component. -/
@[simp]
theorem originalModuleHomSection_eval (φ : F ⟶ N) (U : X.Opens) (s : Γ(F, U)) :
    localHomEval (originalModuleHomSection φ U) s = φ.app U s := rfl

/-- The local sections come from one original global Hom section. -/
theorem originalModuleHomSection_restrict (φ : F ⟶ N)
    (U W : X.Opens) (hWU : W ≤ U) :
    (localHom F N).presheaf.map (homOfLE hWU).op (originalModuleHomSection φ U) =
      originalModuleHomSection φ W := by
  apply Subtype.ext
  apply NatTrans.ext
  funext V
  rfl

end ArithCoh.RelativeCanonical
