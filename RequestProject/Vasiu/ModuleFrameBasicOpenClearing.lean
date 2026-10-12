import RequestProject.Reuse.AnthropicModuleFrames
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-! # Clearing denominators in actual framed module sections

These two statements transport the structure-sheaf localization theorems through
an actual frame, retaining the original restriction maps and scalar action.
They are the local ingredients for base localization of divisor sections.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}

/-- On a compact quasi-separated framed open, every localized section has a
power multiple which extends as an original section. -/
theorem frame_exists_eq_pow_smul
    (ξ : Γ(M, U)) (hξ : IsFrameOn ξ U)
    (hU : IsCompact U.1) (hU' : IsQuasiSeparated U.1)
    (f : Γ(X, U)) (x : Γ(M, X.basicOpen f)) :
    ∃ (n : ℕ) (y : Γ(M, U)),
      M.presheaf.map (homOfLE (X.basicOpen_le f)).op y =
        (X.presheaf.map (homOfLE (X.basicOpen_le f)).op f) ^ n • x := by
  obtain ⟨a, ha⟩ := (hξ.bijective (X.basicOpen_le f) (X.basicOpen_le f)).surjective x
  obtain ⟨n, b, hb⟩ :=
    exists_eq_pow_mul_of_isCompact_of_isQuasiSeparated X U hU hU' f a
  refine ⟨n, b • ξ, ?_⟩
  rw [M.map_smul]
  have hb' : X.presheaf.map (homOfLE (X.basicOpen_le f)).op b =
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op f) ^ n * a := hb
  dsimp only at ha
  rw [hb', mul_smul, ha]

/-- Vanishing after basic-open restriction is killed by a power of the actual
localizing function on a compact framed open. -/
theorem frame_exists_pow_smul_eq_zero
    (ξ : Γ(M, U)) (hξ : IsFrameOn ξ U) (hU : IsCompact U.1)
    (f : Γ(X, U)) (x : Γ(M, U))
    (hx : M.presheaf.map (homOfLE (X.basicOpen_le f)).op x = 0) :
    ∃ n : ℕ, f ^ n • x = 0 := by
  have hself : M.presheaf.map (homOfLE (le_refl U)).op ξ = ξ := by
    change M.presheaf.map (𝟙 (.op U)) ξ = ξ
    exact ConcreteCategory.congr_hom (M.presheaf.map_id (.op U)) ξ
  obtain ⟨a, ha⟩ := (hξ.bijective (le_refl U) (le_refl U)).surjective x
  rw [hself] at ha
  have hzero : X.presheaf.map (homOfLE (X.basicOpen_le f)).op a = 0 := by
    apply (hξ.smul_eq_zero_iff (X.basicOpen_le f) (X.basicOpen_le f) _).mp
    exact (M.map_smul (homOfLE (X.basicOpen_le f)) a ξ).symm.trans
      ((congrArg (M.presheaf.map (homOfLE (X.basicOpen_le f)).op) ha).trans hx)
  obtain ⟨n, hn⟩ :=
    exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact X hU a f hzero
  refine ⟨n, ?_⟩
  rw [← ha, smul_smul, hn, zero_smul]

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.frame_exists_eq_pow_smul
#print axioms AlgebraicGeometry.Scheme.Modules.frame_exists_pow_smul_eq_zero
