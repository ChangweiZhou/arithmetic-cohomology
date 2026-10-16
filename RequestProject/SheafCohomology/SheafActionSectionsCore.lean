module

public import RequestProject.SheafCohomology.SheafActionCohomologyCore
public import RequestProject.SheafCohomology.CechCriterionCore

@[expose] public section
noncomputable section
universe u v
namespace ArithCoh.SheafCoh
open CategoryTheory Opposite TopologicalSpace Limits
variable {X : TopCat.{u}}

namespace SheafRAction

variable {R : Type v} [CommRing R] {A : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
  (ρ : SheafRAction R A)

/-- The action of `r` on sections over `W`. -/
def smul (W : Opens X) (r : R) : A.val.obj (op W) →+ A.val.obj (op W) :=
  ((ρ.act r).val.app (op W)).hom

lemma smul_apply (W : Opens X) (r : R) (x : A.val.obj (op W)) :
    ρ.smul W r x = (ρ.act r).val.app (op W) x := rfl


lemma smul_one (W : Opens X) (x : A.val.obj (op W)) : ρ.smul W 1 x = x := by
  rw [smul_apply, ρ.act_one]; rfl

lemma smul_mul (W : Opens X) (r s : R) (x : A.val.obj (op W)) :
    ρ.smul W (r * s) x = ρ.smul W r (ρ.smul W s x) := by
  rw [smul_apply, ρ.act_mul]; rfl

lemma smul_add (W : Opens X) (r s : R) (x : A.val.obj (op W)) :
    ρ.smul W (r + s) x = ρ.smul W r x + ρ.smul W s x := by
  rw [smul_apply, ρ.act_add]; rfl

lemma smul_zero' (W : Opens X) (x : A.val.obj (op W)) : ρ.smul W 0 x = 0 := by
  rw [smul_apply, ρ.act_zero]; rfl

lemma smul_naturality {W W' : Opens X} (h : W' ≤ W) (r : R) (x : A.val.obj (op W)) :
    ρ.smul W' r (sres A h x) = sres A h (ρ.smul W r x) :=
  sres_naturality (ρ.act r) h x

end SheafRAction

end ArithCoh.SheafCoh
