module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! Actual sections of a finite free sheaf, with coordinate projections.
The comparison uses finite biproducts and preservation of finite limits, not an
incorrect assertion that arbitrary sheaf coproducts are sectionwise coproducts. -/
@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
namespace ArithCoh.RelativeCanonical
variable {C : Type} [Category.{0} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{0})
  [HasWeakSheafify J AddCommGrpCat.{0}] [J.WEqualsLocallyBijective AddCommGrpCat.{0}]
  [J.HasSheafCompose (forget₂ RingCat.{0} AddCommGrpCat.{0})]

local instance : HasFiniteBiproducts (SheafOfModules.{0} R) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- The j-th coordinate projection of the finite free module sheaf. -/
def freeSheafProjection (n : ℕ) (j : Fin n) :
    SheafOfModules.free (R := R) (Fin n) ⟶ SheafOfModules.unit R :=
  (biproductIso (fun _ : Fin n => SheafOfModules.unit R)).inv ≫
    Pi.π (fun _ : Fin n => SheafOfModules.unit R) j

/-- Actual finite free sections are tuples of actual structure-sheaf sections. -/
def freeSheafEvaluationIso (n : ℕ) (U : Cᵒᵖ) :
    (SheafOfModules.evaluation R U).obj (SheafOfModules.free (R := R) (Fin n)) ≅
      ModuleCat.of (R.val.obj U) (Fin n → R.val.obj U) :=
  (SheafOfModules.evaluation R U).mapIso
    (biproductIso (fun _ : Fin n => SheafOfModules.unit R)).symm ≪≫
    PreservesProduct.iso (SheafOfModules.evaluation R U) (fun _ : Fin n => SheafOfModules.unit R) ≪≫
    ModuleCat.piIsoPi _

/-- The comparison really extracts the categorical coordinate projections. -/
theorem freeSheafEvaluationIso_projection (n : ℕ) (U : Cᵒᵖ) (j : Fin n) :
    (freeSheafEvaluationIso R n U).hom ≫
      ModuleCat.ofHom (LinearMap.proj j : (Fin n → R.val.obj U) →ₗ[R.val.obj U] R.val.obj U) =
    (SheafOfModules.evaluation R U).map (freeSheafProjection R n j) := by
  simp only [freeSheafEvaluationIso, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, Category.assoc,
    ModuleCat.piIsoPi_hom_ker_subtype, PreservesProduct.iso_hom, piComparison_comp_π,
    freeSheafProjection, CategoryTheory.Functor.map_comp]
  rfl

end ArithCoh.RelativeCanonical
