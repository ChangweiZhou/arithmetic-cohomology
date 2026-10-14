module

public import RequestProject.SheafCohomology.SheafActionSectionsCore

/-! Exact original section module carrier and scalar action for the genuine pushforward maps. -/
@[expose] public noncomputable section
universe u v
open CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.SheafCoh
variable {X : TopCat.{u}} {R : Type v} [CommRing R]
  {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (ρ : SheafRAction R F)

/-- Sections `F(W)`, as an `R`-module through `ρ`. -/
def RSec (_ρ : SheafRAction R F) (W : Opens X) : Type u := F.val.obj (op W)

instance (W : Opens X) : AddCommGroup (RSec ρ W) :=
  inferInstanceAs (AddCommGroup (F.val.obj (op W)))

instance (W : Opens X) : Module R (RSec ρ W) where
  smul r x := ρ.smul W r x
  one_smul x := ρ.smul_one W x
  mul_smul r s x := ρ.smul_mul W r s x
  smul_zero r := map_zero (ρ.smul W r)
  smul_add r x y := map_add (ρ.smul W r) x y
  add_smul r s x := ρ.smul_add W r s x
  zero_smul x := ρ.smul_zero' W x

lemma RSec.smul_def {W : Opens X} (r : R) (x : RSec ρ W) :
    r • x = (ρ.act r).val.app (op W) x := rfl

end ArithCoh.SheafCoh
