import RequestProject.Vasiu.ModuleLocalHomPresheaf
import Mathlib.CategoryTheory.Sites.Subsheaf

/-! # The canonical local-linear-map presheaf is a sheaf

The ambient additive Hom presheaf is already a sheaf. Scalar linearity is
local: after restricting a proposed scalar identity to a covering, it is
the scalar identity of the local linear maps. Separatedness of the target
module sheaf supplies the global identity.
-/

noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M N : X.Modules)

/-- Local O-linear morphisms form a sheaf, without any local freeness
hypothesis on either module. -/
theorem localLinearHomPresheaf_isSheaf :
    CategoryTheory.Presheaf.IsSheaf (_root_.Opens.grothendieckTopology X)
      (localLinearHomPresheaf M N) := by
  let J := _root_.Opens.grothendieckTopology X
  have hA : Presieve.IsSheaf J
      (CategoryTheory.presheafHom M.presheaf N.presheaf) :=
    (CategoryTheory.isSheaf_iff_isSheaf_of_type J _).mp
      (CategoryTheory.Presheaf.IsSheaf.hom M.presheaf N.presheaf N.isSheaf)
  have hN : CategoryTheory.Presheaf.IsSheaf J
      (N.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) :=
    CategoryTheory.Presheaf.isSheaf_comp_of_isSheaf _ _ _ N.isSheaf
  rw [CategoryTheory.isSheaf_iff_isSheaf_of_type]
  change Presieve.IsSheaf J (localLinearHomSubfunctor M N).toFunctor
  apply (Subfunctor.isSheaf_iff (localLinearHomSubfunctor M N) hA).2
  intro U f hf
  intro V r s
  let S := (localLinearHomSubfunctor M N).sieveOfSection f
  have hS : S.pullback V.hom ∈ J V.left := J.pullback_stable V.hom hf
  apply (hN.isSheafFor (S.pullback V.hom) hS).isSeparatedFor.ext
  intro W i hi
  change IsLinearLocalHom M N
    ((CategoryTheory.presheafHom M.presheaf N.presheaf).map
      (i ≫ V.hom).op f) at hi
  have hlin := hi (Over.mk (𝟙 W)) (X.presheaf.map i.op r)
    (M.presheaf.map i.op s)
  simp only [CategoryTheory.presheafHom_map_app_op_mk_id] at hlin
  let j : Over.mk (i ≫ V.hom) ⟶ V := Over.homMk i
  have hnat (z : Γ(M, V.left)) :
      f.app (op (Over.mk (i ≫ V.hom))) (M.presheaf.map i.op z) =
        N.presheaf.map i.op (f.app (op V) z) :=
    ConcreteCategory.congr_hom (f.naturality j.op) z
  change N.presheaf.map i.op (f.app (op V) (r • s)) =
    N.presheaf.map i.op (r • (show Γ(N, V.left) from f.app (op V) s))
  rw [N.map_smul, ← hnat (r • s), ← hnat s, M.map_smul]
  exact hlin

/-- The actual sheaf of types underlying local O-linear morphisms. -/
def localLinearHomTypeSheaf :
    Sheaf (_root_.Opens.grothendieckTopology X) (Type u) :=
  ⟨localLinearHomPresheaf M N, localLinearHomPresheaf_isSheaf M N⟩

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.localLinearHomPresheaf_isSheaf
