import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Sites.SheafHom
import Mathlib.CategoryTheory.Subfunctor.Basic

/-! # Canonical local O-linear maps on every subopen

The ambient Hom presheaf already supplies additive maps on every subopen,
with their restriction compatibility. The linear subfunctor imposes the
actual structure-sheaf scalar action at each subopen. No local frame or
existence of a dual sheaf is an input.
-/

noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M N : X.Modules)

/-- Scalar compatibility for an additive local natural transformation. -/
def IsLinearLocalHom {U : X.Opens}
    (f : (CategoryTheory.presheafHom M.presheaf N.presheaf).obj (op U)) : Prop :=
  ∀ (V : Over U) (r : Γ(X, V.left)) (s : Γ(M, V.left)),
    f.app (op V) (r • s) = r • (show Γ(N, V.left) from f.app (op V) s)

/-- The local O-linear maps form a canonical subfunctor of the additive Hom
presheaf. Restriction retains the maps on all smaller subopens. -/
def localLinearHomSubfunctor :
    Subfunctor (CategoryTheory.presheafHom M.presheaf N.presheaf) where
  obj U := { f | IsLinearLocalHom M N f }
  map {U V} i f hf := by
    intro W r s
    exact hf ((Over.map i.unop).obj W) r s

/-- The canonical type-valued presheaf of local O-linear maps. -/
def localLinearHomPresheaf : X.Opensᵒᵖ ⥤ Type u :=
  (localLinearHomSubfunctor M N).toFunctor

/-- Local O-linear maps defined on U, including their action on all subopens. -/
abbrev LocalLinearHom (U : X.Opens) : Type u :=
  (localLinearHomPresheaf M N).obj (op U)

namespace LocalLinearHom

variable {M N} {U : X.Opens}

/-- The actual linear component of a local map at a subopen. -/
def app (f : LocalLinearHom M N U) (V : Over U) :
    Γ(M, V.left) →ₗ[Γ(X, V.left)] Γ(N, V.left) where
  toFun := f.val.app (op V)
  map_add' := fun s t =>
    (show Γ(M, V.left) →+ Γ(N, V.left) from (f.val.app (op V)).hom).map_add s t
  map_smul' := f.property V

/-- Local linear maps commute with the actual restrictions of both sheaves. -/
theorem app_naturality (f : LocalLinearHom M N U)
    {V W : Over U} (i : W ⟶ V) (s : Γ(M, V.left)) :
    f.app W (M.presheaf.map i.left.op s) =
      N.presheaf.map i.left.op (f.app V s) :=
  ConcreteCategory.congr_hom (f.val.naturality i.op) s

/-- Restrict a local linear map along an open inclusion. -/
def restrict (f : LocalLinearHom M N U) {V : X.Opens} (hVU : V ≤ U) :
    LocalLinearHom M N V :=
  (localLinearHomPresheaf M N).map (homOfLE hVU).op f

@[simp]
theorem restrict_app (f : LocalLinearHom M N U) {V : X.Opens}
    (hVU : V ≤ U) (W : Over V) (s : Γ(M, W.left)) :
    (f.restrict hVU).app W s =
      f.app ((Over.map (homOfLE hVU)).obj W) s := rfl

/-- Evaluate a local map at a section on its own domain. -/
def eval (f : LocalLinearHom M N U) :
    Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) :=
  f.app (Over.mk (𝟙 U))

end LocalLinearHom
end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.localLinearHomSubfunctor
#print axioms AlgebraicGeometry.Scheme.Modules.LocalLinearHom.app_naturality
