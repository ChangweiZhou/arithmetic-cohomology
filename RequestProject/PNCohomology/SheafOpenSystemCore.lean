module

public import RequestProject.PNCohomology.CechSystemCore
public import RequestProject.SheafCohomology.CechCriterionCore

/-! Exact original declaration bodies with narrow imports. Source-only preparation; uncompiled.
This cut preserves the actual cochains, cycles and maps and proves no full S6/signed insertion comparison. -/

@[expose] public section
noncomputable section

universe u u'

namespace ArithCoh.SheafCech

open CategoryTheory Opposite TopologicalSpace Finset ArithCoh.SheafCoh ArithCoh.CechSys

variable {X : TopCat.{u}} {ι : Type u'} [LinearOrder ι]

/-- A family of opens indexed by finite subsets, compatible with unions and intersections. -/
structure OpenSys (X : TopCat.{u}) (ι : Type u') [DecidableEq ι] where
  /-- The open attached to `I`. -/
  O : Finset ι → Opens X
  union : ∀ I J : Finset ι, O (I ∪ J) = O I ⊓ O J

namespace OpenSys

variable (O : OpenSys X ι)

lemma anti {I J : Finset ι} (h : I ⊆ J) : O.O J ≤ O.O I := by
  have := O.union I J
  rw [union_eq_right.2 h] at this
  rw [this]
  exact inf_le_left

/-- The shifted system `I ↦ O (I ∪ {a})`. -/
def shift (a : ι) : OpenSys X ι where
  O I := O.O (insert a I)
  union I J := by rw [insert_union_distrib, O.union]

end OpenSys

variable (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})

/-- **The Čech system of an abelian sheaf** on an `OpenSys`. -/
def sys (O : OpenSys X ι) : System.{u', u, 0} ι ℤ where
  M I := F.val.obj (op (O.O I))
  ρ h := (sres F (O.anti h)).toIntLinearMap
  ρ_id _ x := sres_refl F _ x
  ρ_comp _ _ x := sres_sres F _ _ x

@[simp] lemma sys_ρ (O : OpenSys X ι) {I J : Finset ι} (h : I ⊆ J)
    (x : F.val.obj (op (O.O I))) : (sys F O).ρ h x = sres F (O.anti h) x := rfl


end ArithCoh.SheafCech
