import RequestProject.Vasiu.ModuleFrameBasicOpenClearing
import Mathlib.Algebra.Module.LocalizedModule.Basic

/-! # The original basic-open restriction as a module localization

The target retains the original sections, with scalars restricted along the
actual structure-sheaf restriction. The two denominator-clearing properties
prove the universal localized-module structure for this literal map.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules) {U : X.Opens} (f : Γ(X, U))

local instance basicOpenSectionModule : Module Γ(X, U) Γ(M, X.basicOpen f) :=
  Module.compHom _ (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom

/-- The literal section restriction with its induced coefficient action. -/
def basicOpenSectionRestrictionLinear : Γ(M, U) →ₗ[Γ(X, U)] Γ(M, X.basicOpen f) where
  toFun x := M.presheaf.map (homOfLE (X.basicOpen_le f)).op x
  map_add' x y := _root_.map_add (ConcreteCategory.hom (M.presheaf.map (homOfLE (X.basicOpen_le f)).op)) x y
  map_smul' a x := M.map_smul (homOfLE (X.basicOpen_le f)) a x

/-- Construct localization from actual numerator extension and actual power torsion. -/
theorem basicOpenSectionRestriction_isLocalizedModule
    (hnum : ∀ x : Γ(M, X.basicOpen f), ∃ (n : ℕ) (y : Γ(M, U)),
      M.presheaf.map (homOfLE (X.basicOpen_le f)).op y =
        (X.presheaf.map (homOfLE (X.basicOpen_le f)).op f) ^ n • x)
    (hker : ∀ x : Γ(M, U),
      M.presheaf.map (homOfLE (X.basicOpen_le f)).op x = 0 → ∃ n : ℕ, f ^ n • x = 0) :
    IsLocalizedModule (Submonoid.powers f) (basicOpenSectionRestrictionLinear M f) := by
  constructor
  · rintro ⟨_, n, rfl⟩
    apply (Module.End.isUnit_iff _).mpr
    change Function.Bijective (fun x : Γ(M, X.basicOpen f) =>
      X.presheaf.map (homOfLE (X.basicOpen_le f)).op (f ^ n) • x)
    rw [map_pow]
    have hunit : IsUnit ((X.presheaf.map (homOfLE (X.basicOpen_le f)).op f) ^ n) :=
      IsUnit.pow n (RingedSpace.isUnit_res_basicOpen _ f)
    exact hunit.smul_bijective
  · intro x
    obtain ⟨n, y, hy⟩ := hnum x
    refine ⟨⟨y, ⟨f ^ n, n, rfl⟩⟩, ?_⟩
    change X.presheaf.map (homOfLE (X.basicOpen_le f)).op (f ^ n) • x =
      M.presheaf.map (homOfLE (X.basicOpen_le f)).op y
    rw [map_pow]
    exact hy.symm
  · intro x y hxy
    have hz : M.presheaf.map (homOfLE (X.basicOpen_le f)).op (x - y) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hxy
    obtain ⟨n, hn⟩ := hker (x - y) hz
    refine ⟨⟨f ^ n, n, rfl⟩, ?_⟩
    change f ^ n • x = f ^ n • y
    rw [← sub_eq_zero, ← smul_sub]
    exact hn

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.basicOpenSectionRestrictionLinear
#print axioms AlgebraicGeometry.Scheme.Modules.basicOpenSectionRestriction_isLocalizedModule
