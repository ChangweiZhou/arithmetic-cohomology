import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.Ring.Basic
noncomputable section
open CategoryTheory
open scoped TensorProduct ChangeOfRings
namespace ArithCoh.Archimedean.H1BaseChange
universe u

theorem scalarExtensionUnit_map_apply {B A : CommRingCat.{u}} (φ : B ⟶ A)
    (M : ModuleCat.{u} B) (P : ModuleCat.{u} A)
    (k : (ModuleCat.extendScalars φ.hom).obj M ⟶ P) (s : M) :
    ((ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app M ≫
      (ModuleCat.restrictScalars φ.hom).map k) s =
    k ((1 : A) ⊗ₜ[B,φ.hom] s) := rfl

end ArithCoh.Archimedean.H1BaseChange
