module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Topology.Sheaves.Sheaf

/-! Actual small-Ext and injective-resolution foundations for abelian sheaves.
The coefficient-category instance is extracted unchanged from P1SheafCohomology;
the conclusions use the official Grothendieck-abelian category construction. -/

@[expose] public section
noncomputable section
universe u
open CategoryTheory TopologicalSpace

/-- The category of abelian groups `AddCommGrpCat.{u}` is a Grothendieck abelian category. This is
transported from `ModuleCat.{u} (ULift ℤ)`. It provides injective resolutions (and hence
`HasExt`) for abelian sheaves. -/
instance ArithCoh.SheafCoh.addCommGrpCat_isGrothendieckAbelian :
    IsGrothendieckAbelian.{u} AddCommGrpCat.{u} :=
  IsGrothendieckAbelian.of_equivalence
    ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv (ULift.ringEquiv (R := ℤ))).symm.trans
      (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).asEquivalence)

namespace ArithCoh.SheafCoh

/-- Abelian sheaves on the actual open site have small Ext in the base universe. -/
theorem abelianSheaf_hasExt (X : TopCat.{u}) :
    HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) := by
  infer_instance

/-- The same original sheaf category has actual injective presentations. -/
theorem abelianSheaf_enoughInjectives (X : TopCat.{u}) :
    EnoughInjectives (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) := by
  infer_instance

end ArithCoh.SheafCoh
