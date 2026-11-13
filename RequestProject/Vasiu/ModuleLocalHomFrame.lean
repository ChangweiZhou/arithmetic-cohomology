import RequestProject.Vasiu.ModuleLocalHomPresheaf
import RequestProject.Reuse.AnthropicModuleFrames

/-! # Canonical local linear coordinates of a frame

A genuine frame gives compatible linear coordinates on every subopen.
These coordinates form an actual section of the canonical local-linear-map
presheaf with target O_X. They will supply the dual frame after the sheaf of
local linear maps is packaged as an O_X-module.
-/

noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}

/-- Scalar multiplication by the restricted frame is a linear equivalence. -/
def frameSectionsEquiv (ξ : Γ(M, U)) (hξ : IsFrameOn ξ U) (V : Over U) :
    Γ(X, V.left) ≃ₗ[Γ(X, V.left)] Γ(M, V.left) :=
  LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton Γ(X, V.left) Γ(M, V.left)
      (M.presheaf.map (homOfLE V.hom.le).op ξ))
    (by simpa using hξ.bijective V.hom.le V.hom.le)

@[simp]
theorem frameSectionsEquiv_apply (ξ : Γ(M, U)) (hξ : IsFrameOn ξ U)
    (V : Over U) (a : Γ(X, V.left)) :
    frameSectionsEquiv ξ hξ V a = SMul.smul (M := Γ(X, V.left)) (α := Γ(M, V.left)) a
      (M.presheaf.map (homOfLE V.hom.le).op ξ) := rfl

/-- Coordinates of a genuine frame commute with arbitrary restriction. -/
theorem frameCoordinates_naturality (ξ : Γ(M, U)) (hξ : IsFrameOn ξ U)
    {V W : Over U} (i : W ⟶ V) (s : Γ(M, V.left)) :
    (frameSectionsEquiv ξ hξ W).symm (M.presheaf.map i.left.op s) =
      X.presheaf.map i.left.op ((frameSectionsEquiv ξ hξ V).symm s) := by
  have hr : M.presheaf.map i.left.op (M.presheaf.map (homOfLE V.hom.le).op ξ) =
      M.presheaf.map (homOfLE W.hom.le).op ξ := by
    have hh : (homOfLE V.hom.le).op ≫ i.left.op = (homOfLE W.hom.le).op :=
      Subsingleton.elim _ _
    have hm := M.presheaf.map_comp (homOfLE V.hom.le).op i.left.op
    rw [hh] at hm
    exact (ConcreteCategory.congr_hom hm ξ).symm
  apply (frameSectionsEquiv ξ hξ W).injective
  rw [LinearEquiv.apply_symm_apply]
  change M.presheaf.map i.left.op s =
    SMul.smul (M := Γ(X, W.left)) (α := Γ(M, W.left))
      (X.presheaf.map i.left.op ((frameSectionsEquiv ξ hξ V).symm s))
      (M.presheaf.map (homOfLE W.hom.le).op ξ)
  rw [← hr]
  exact (congrArg (fun z : Γ(M, V.left) => M.presheaf.map i.left.op z)
    ((frameSectionsEquiv ξ hξ V).apply_symm_apply s)).symm.trans
      (M.map_smul i.left ((frameSectionsEquiv ξ hξ V).symm s)
        (M.presheaf.map (homOfLE V.hom.le).op ξ))

/-- The local coordinate map of the frame, as an actual local O-linear map. -/
def frameLocalHom (ξ : Γ(M, U)) (hξ : IsFrameOn ξ U) :
    LocalLinearHom M (SheafOfModules.unit X.ringCatSheaf) U := by
  let f : (Over.forget U).op ⋙ M.presheaf ⟶
      (Over.forget U).op ⋙ Scheme.Modules.presheaf (SheafOfModules.unit X.ringCatSheaf) :=
    { app V := AddCommGrpCat.ofHom
        ((frameSectionsEquiv ξ hξ V.unop).symm.toLinearMap.toAddMonoidHom)
      naturality := by
        intro V W i
        ext s
        exact frameCoordinates_naturality ξ hξ i.unop s }
  exact ⟨f, fun V a s => (frameSectionsEquiv ξ hξ V).symm.map_smul a s⟩

/-- The coordinate map sends a scalar multiple of the actual restricted frame
back to its scalar, on every subopen. -/
@[simp]
theorem frameLocalHom_app_smul (ξ : Γ(M, U)) (hξ : IsFrameOn ξ U)
    (V : Over U) (a : Γ(X, V.left)) :
    (frameLocalHom ξ hξ).app V (SMul.smul (M := Γ(X, V.left)) (α := Γ(M, V.left)) a
      (M.presheaf.map (homOfLE V.hom.le).op ξ)) = a :=
  (frameSectionsEquiv ξ hξ V).symm_apply_apply a

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.frameCoordinates_naturality
#print axioms AlgebraicGeometry.Scheme.Modules.frameLocalHom
#print axioms AlgebraicGeometry.Scheme.Modules.frameLocalHom_app_smul
