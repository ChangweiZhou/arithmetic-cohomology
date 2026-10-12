import RequestProject.Vasiu.ModuleLocalHomPresheaf
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-! # Pointwise addition of canonical local linear maps

The O-linear local maps form an additive subgroup of the ambient natural
transformations. Restriction is additive, so their existing type-valued
presheaf lifts to an actual presheaf of abelian groups.
-/

noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M N : X.Modules)

/-- The additive subgroup cut out by local structure-sheaf linearity. -/
def localLinearHomAddSubgroup (U : X.Opens) :
    AddSubgroup ((Over.forget U).op ⋙ M.presheaf ⟶
      (Over.forget U).op ⋙ N.presheaf) where
  carrier := { f | IsLinearLocalHom M N f }
  zero_mem' := by
    intro V r s
    change (0 : Γ(N, V.left)) = r • 0
    exact (smul_zero r).symm
  add_mem' := by
    intro f g hf hg V r s
    change f.app (op V) (r • s) + g.app (op V) (r • s) =
      r • (show Γ(N, V.left) from f.app (op V) s + g.app (op V) s)
    rw [hf, hg, smul_add]
  neg_mem' := by
    intro f hf V r s
    change -(f.app (op V) (r • s)) =
      r • (show Γ(N, V.left) from -(f.app (op V) s))
    rw [hf, smul_neg]

instance localLinearHomAddCommGroup (U : X.Opens) :
    AddCommGroup (LocalLinearHom M N U) :=
  inferInstanceAs (AddCommGroup (localLinearHomAddSubgroup M N U))

namespace LocalLinearHom

variable {M N} {U : X.Opens}

@[simp]
theorem zero_app (V : Over U) (s : Γ(M, V.left)) :
    (0 : LocalLinearHom M N U).app V s = 0 := rfl

@[simp]
theorem add_app (f g : LocalLinearHom M N U) (V : Over U) (s : Γ(M, V.left)) :
    (f + g).app V s = f.app V s + g.app V s := rfl

@[simp]
theorem neg_app (f : LocalLinearHom M N U) (V : Over U) (s : Γ(M, V.left)) :
    (-f).app V s = -(f.app V s) := rfl

end LocalLinearHom

/-- The additive presheaf with exactly the canonical local linear maps as
sections and the original restrictions. -/
def localLinearHomAbPresheaf : X.Opensᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (LocalLinearHom M N U.unop)
  map i := AddCommGrpCat.ofHom
    { toFun := (localLinearHomPresheaf M N).map i
      map_zero' := by apply Subtype.ext; rfl
      map_add' := by intro f g; apply Subtype.ext; rfl }
  map_id U := by
    ext f
    exact congrFun ((localLinearHomPresheaf M N).map_id U) f
  map_comp i j := by
    ext f
    exact congrFun ((localLinearHomPresheaf M N).map_comp i j) f

@[simp]
theorem localLinearHomAbPresheaf_forget :
    localLinearHomAbPresheaf M N ⋙ CategoryTheory.forget AddCommGrpCat =
      localLinearHomPresheaf M N := rfl

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.localLinearHomAddSubgroup
#print axioms AlgebraicGeometry.Scheme.Modules.localLinearHomAbPresheaf
