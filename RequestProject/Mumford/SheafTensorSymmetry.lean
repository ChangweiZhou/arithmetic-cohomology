module

public import RequestProject.Mumford.ExternalTensorSections
public import RequestProject.SerreLambda.SheafTensorSectionExt

/-! Canonical commutation of actual tensor sheaves, from presheaf tensor commutation and sheafification. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped TensorProduct

namespace ArithCoh.Mumford.SheafTensorSymmetry
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda

variable {X : Scheme.{0}}

/-- Actual sectionwise tensor commutation is a natural isomorphism of module presheaves. -/
def presheafTensorCommIso (F G : X.Modules) :
    PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) F.val G.val ≅
      PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) G.val F.val :=
  PresheafOfModules.isoMk
    (fun W => (TensorProduct.comm Γ(X, W.unop) Γ(F, W.unop) Γ(G, W.unop)).toModuleIso)
    (by
      intro W W' h
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro x y
      rfl)

@[simp] theorem presheafTensorCommIso_tmul (F G : X.Modules) (W : X.Opens)
    (x : Γ(F, W)) (y : Γ(G, W)) :
    (presheafTensorCommIso F G).hom.app (op W) (x ⊗ₜ[Γ(X, W)] y) =
      y ⊗ₜ[Γ(X, W)] x := rfl

/-- The reversed presheaf symmetry is the actual inverse. -/
theorem presheafTensorCommIso_symm (F G : X.Modules) :
    presheafTensorCommIso G F = (presheafTensorCommIso F G).symm := by
  apply Iso.ext
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  rfl

/-- Genuine commutation of module sheaves is the sheafification of sectionwise commutation. -/
def sheafTensorCommIso (F G : X.Modules) : sheafTensor F G ≅ sheafTensor G F :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).mapIso
    (presheafTensorCommIso F G)

/-- The actual sheafification unit fixes the pure-section normalization. -/
@[simp] theorem sheafTensorCommIso_section (F G : X.Modules) (W : X.Opens)
    (x : Γ(F, W)) (y : Γ(G, W)) :
    (sheafTensorCommIso F G).hom.app W
      (sheafTensorSection F G W (x ⊗ₜ[Γ(X, W)] y)) =
    sheafTensorSection G F W (y ⊗ₜ[Γ(X, W)] x) := by
  have h := congrArg (fun k => ((k.app (op W)).hom) (x ⊗ₜ[Γ(X, W)] y))
    ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).unit.naturality
      (presheafTensorCommIso F G).hom)
  exact h.symm

/-- Naturality refers to the actual original factor morphisms. -/
@[reassoc] theorem sheafTensorCommIso_naturality
    {F F' G G' : X.Modules} (f : F ⟶ F') (g : G ⟶ G') :
    sheafTensorMap f g ≫ (sheafTensorCommIso F' G').hom =
      (sheafTensorCommIso F G).hom ≫ sheafTensorMap g f := by
  apply sheafTensorSection_hom_ext
  intro W x y
  change (sheafTensorCommIso F' G').hom.app W
      ((sheafTensorMap f g).app W (sheafTensorSection F G W (x ⊗ₜ[Γ(X, W)] y))) =
    (sheafTensorMap g f).app W
      ((sheafTensorCommIso F G).hom.app W (sheafTensorSection F G W (x ⊗ₜ[Γ(X, W)] y)))
  rw [sheafTensorSection_map, sheafTensorCommIso_section,
    sheafTensorCommIso_section, sheafTensorSection_map]

/-- Sheaf commutation retains the actual presheaf inverse. -/
theorem sheafTensorCommIso_symm (F G : X.Modules) :
    sheafTensorCommIso G F = (sheafTensorCommIso F G).symm := by
  unfold sheafTensorCommIso
  rw [presheafTensorCommIso_symm]
  rfl

/-- The genuine sheaf commutations compose to the identity. -/
@[reassoc] theorem sheafTensorCommIso_squared (F G : X.Modules) :
    (sheafTensorCommIso F G).hom ≫ (sheafTensorCommIso G F).hom = 𝟙 _ := by
  rw [sheafTensorCommIso_symm]
  exact (sheafTensorCommIso F G).hom_inv_id

/-- All actual sections obey restriction naturality; no sectionwise tensor surjectivity is used. -/
theorem sheafTensorCommIso_res (F G : X.Modules) {W W' : X.Opens} (h : W' ≤ W)
    (z : Γ(sheafTensor F G, W)) :
    (sheafTensorCommIso F G).hom.app W'
      ((sheafTensor F G).presheaf.map (homOfLE h).op z) =
    (sheafTensor G F).presheaf.map (homOfLE h).op
      ((sheafTensorCommIso F G).hom.app W z) :=
  PresheafOfModules.naturality_apply (sheafTensorCommIso F G).hom.val (homOfLE h).op z

/-- Actual external products exchange the original two pullback sections. -/
theorem externalSection_comm
    {P Y : Scheme.{0}} (a : P ⟶ X) (b : P ⟶ Y) (F : X.Modules) (G : Y.Modules)
    (U : X.Opens) (V : Y.Opens) (W : P.Opens)
    (hU : W ≤ a ⁻¹ᵁ U) (hV : W ≤ b ⁻¹ᵁ V) (x : Γ(F, U)) (y : Γ(G, V)) :
    (sheafTensorCommIso ((Scheme.Modules.pullback a).obj F)
      ((Scheme.Modules.pullback b).obj G)).hom.app W
      (ExternalTensorSections.externalSection a b F G U V W hU hV x y) =
    ExternalTensorSections.externalSection b a G F V U W hV hU y x := by
  exact sheafTensorCommIso_section _ _ W _ _

end ArithCoh.Mumford.SheafTensorSymmetry
