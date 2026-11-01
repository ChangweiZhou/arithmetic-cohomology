import RequestProject.Vasiu.ModuleLocalHom
import RequestProject.Vasiu.ModuleLocalHomFrame

/-! # Actual local frames of the canonical dual module sheaf

The coordinate map of a frame is a section of the actual dual sheaf.
Evaluation on the original restricted frame is an explicit inverse to
scalar multiplication by this dual section on every subopen.
-/

noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}

/-- The restricted coordinate map still sends every scalar multiple of the
restricted original frame to its scalar. -/
theorem frameLocalHom_restrict_app_smul (ξ : Γ(M, U)) (hξ : IsFrameOn ξ U)
    {V : X.Opens} (hVU : V ≤ U) (W : Over V) (a : Γ(X, W.left)) :
    ((frameLocalHom ξ hξ).restrict hVU).app W
        (HSMul.hSMul (α := Γ(X, W.left)) (β := Γ(M, W.left)) a
          (M.presheaf.map (homOfLE W.hom.le).op
            (M.presheaf.map (homOfLE hVU).op ξ))) = a := by
  rw [LocalLinearHom.restrict_app]
  have hr : M.presheaf.map (homOfLE W.hom.le).op
        (M.presheaf.map (homOfLE hVU).op ξ) =
      M.presheaf.map (homOfLE ((Over.map (homOfLE hVU)).obj W).hom.le).op ξ := by
    have hh : (homOfLE hVU).op ≫ (homOfLE W.hom.le).op =
        (homOfLE ((Over.map (homOfLE hVU)).obj W).hom.le).op :=
      Subsingleton.elim _ _
    have hm := M.presheaf.map_comp (homOfLE hVU).op (homOfLE W.hom.le).op
    rw [hh] at hm
    exact (ConcreteCategory.congr_hom hm ξ).symm
  rw [hr]
  exact frameLocalHom_app_smul ξ hξ ((Over.map (homOfLE hVU)).obj W) a

/-- The restricted coordinate map evaluates to one on the original frame. -/
theorem frameLocalHom_restrict_eval_frame (ξ : Γ(M, U)) (hξ : IsFrameOn ξ U)
    {V : X.Opens} (hVU : V ≤ U) :
    ((frameLocalHom ξ hξ).restrict hVU).eval
      (M.presheaf.map (homOfLE hVU).op ξ) = (1 : Γ(X, V)) := by
  have hid : (homOfLE (Over.mk (𝟙 V)).hom.le : V ⟶ V) = 𝟙 V :=
    Subsingleton.elim _ _
  have hr : M.presheaf.map (homOfLE (Over.mk (𝟙 V)).hom.le).op
      (M.presheaf.map (homOfLE hVU).op ξ) =
        M.presheaf.map (homOfLE hVU).op ξ := by
    rw [hid]
    change M.presheaf.map (𝟙 (op V)) (M.presheaf.map (homOfLE hVU).op ξ) = _
    exact ConcreteCategory.congr_hom (M.presheaf.map_id (op V))
      (M.presheaf.map (homOfLE hVU).op ξ)
  have h := frameLocalHom_restrict_app_smul ξ hξ hVU (Over.mk (𝟙 V)) 1
  rw [hr] at h
  simpa only [LocalLinearHom.eval, one_smul] using h

/-- Every local dual section is the explicit scalar multiple given by its
value on the original frame. This is an equality of maps on all subopens. -/
theorem localLinearHom_eq_smul_frameLocalHom_restrict
    (ξ : Γ(M, U)) (hξ : IsFrameOn ξ U)
    {V : X.Opens} (hVU : V ≤ U)
    (f : LocalLinearHom M (SheafOfModules.unit X.ringCatSheaf) V) :
    f = HSMul.hSMul (α := Γ(X, V))
      (β := LocalLinearHom M (SheafOfModules.unit X.ringCatSheaf) V)
      (f.eval (M.presheaf.map (homOfLE hVU).op ξ))
      ((frameLocalHom ξ hξ).restrict hVU) := by
  apply LocalLinearHom.ext'
  intro W s
  obtain ⟨a, ha⟩ :=
    ((hξ.map (homOfLE hVU)).bijective (W := W.left) W.hom.le
      (W.hom.le.trans hVU)).surjective s
  have ha' : HSMul.hSMul (α := Γ(X, W.left)) (β := Γ(M, W.left)) a
      (M.presheaf.map (homOfLE W.hom.le).op
        (M.presheaf.map (homOfLE hVU).op ξ)) = s := ha
  rw [← ha', (f.app W).map_smul, LocalLinearHom.smul_app]
  have hcoord := frameLocalHom_restrict_app_smul ξ hξ hVU W a
  have hn := f.app_naturality
    (Over.homMk W.hom : W ⟶ Over.mk (𝟙 V))
    (M.presheaf.map (homOfLE hVU).op ξ)
  change f.app W (M.presheaf.map (homOfLE W.hom.le).op
      (M.presheaf.map (homOfLE hVU).op ξ)) =
    X.presheaf.map (homOfLE W.hom.le).op
      (f.eval (M.presheaf.map (homOfLE hVU).op ξ)) at hn
  exact (congrArg (fun z : Γ(X, W.left) => a * z) hn).trans
    ((mul_comm a (X.presheaf.map (homOfLE W.hom.le).op
      (f.eval (M.presheaf.map (homOfLE hVU).op ξ)))).trans
      (congrArg (fun z : Γ(X, W.left) =>
        HMul.hMul (α := Γ(X, W.left)) (β := Γ(X, W.left)) (γ := Γ(X, W.left))
          (X.presheaf.map (homOfLE W.hom.le).op
            (f.eval (M.presheaf.map (homOfLE hVU).op ξ))) z) hcoord).symm)

/-- The canonical coordinate section, now in the actual dual module sheaf. -/
def dualFrame (ξ : Γ(M, U)) (hξ : IsFrameOn ξ U) : Γ(dual M, U) :=
  frameLocalHom ξ hξ

/-- The constructed dual section is a genuine frame on all subopens. -/
theorem isFrameOn_dualFrame (ξ : Γ(M, U)) (hξ : IsFrameOn ξ U) :
    IsFrameOn (dualFrame ξ hξ) U := by
  intro V hVU _
  change Function.Bijective fun a : Γ(X, V) =>
    a • (frameLocalHom ξ hξ).restrict hVU
  refine Function.bijective_iff_has_inverse.2
    ⟨fun f => f.eval (M.presheaf.map (homOfLE hVU).op ξ), ?_, ?_⟩
  · intro a
    have hlin := localHomEval_smul (M := M) (N := SheafOfModules.unit X.ringCatSheaf)
      a (show Γ(localHom M (SheafOfModules.unit X.ringCatSheaf), V) from
        (frameLocalHom ξ hξ).restrict hVU)
      (M.presheaf.map (homOfLE hVU).op ξ)
    exact hlin.trans
      ((congrArg (fun z : Γ(X, V) => a * z)
        (frameLocalHom_restrict_eval_frame ξ hξ hVU)).trans (mul_one a))
  · intro f
    exact (localLinearHom_eq_smul_frameLocalHom_restrict ξ hξ hVU f).symm

/-- The dual frame pairs to one with the original frame. -/
@[simp]
theorem dualFrame_eval_frame (ξ : Γ(M, U)) (hξ : IsFrameOn ξ U) :
    localHomEval (dualFrame ξ hξ) ξ = (1 : Γ(X, U)) := by
  have hid : (homOfLE (Over.mk (𝟙 U)).hom.le : U ⟶ U) = 𝟙 U :=
    Subsingleton.elim _ _
  have hr : M.presheaf.map (homOfLE (Over.mk (𝟙 U)).hom.le).op ξ = ξ := by
    rw [hid]
    change M.presheaf.map (𝟙 (op U)) ξ = ξ
    exact ConcreteCategory.congr_hom (M.presheaf.map_id (op U)) ξ
  have h := frameLocalHom_app_smul ξ hξ (Over.mk (𝟙 U)) 1
  rw [hr] at h
  exact (congrArg ((frameLocalHom ξ hξ).app (Over.mk (𝟙 U)))
    (one_smul Γ(X, U) ξ)).symm.trans h

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.isFrameOn_dualFrame
#print axioms AlgebraicGeometry.Scheme.Modules.dualFrame_eval_frame
