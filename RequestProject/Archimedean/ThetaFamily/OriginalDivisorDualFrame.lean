import RequestProject.Vasiu.ModuleDualFrames
import RequestProject.RelativeCanonical.OriginalModuleHomSection

/-!
# The original divisor inclusion in its actual dual frame

The section is the original module morphism on every subopen. Its scalar
in the dual of a genuine frame is obtained by applying that same morphism
to the frame. Specializing the morphism to an ideal inclusion therefore
gives its literal Cartier equation, without a supplied coordinate relation.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean.ThetaFamily

variable {X : Scheme.{0}} {M : X.Modules} {U : X.Opens}

/-- The actual morphism section on any subopen is the restricted original
coefficient times the restricted dual frame. -/
theorem originalMorphismDualSection_eq_smul_restrict
    (j : M ⟶ SheafOfModules.unit X.ringCatSheaf)
    (ξ : Γ(M, U)) (hξ : IsFrameOn ξ U)
    {V : X.Opens} (hVU : V ≤ U) :
    originalModuleHomSection j V =
      (X.presheaf.map (homOfLE hVU).op (j.app U ξ)) •
        ((dual M).presheaf.map (homOfLE hVU).op (dualFrame ξ hξ)) := by
  have h := localLinearHom_eq_smul_frameLocalHom_restrict ξ hξ hVU
    (originalModuleHomSection j V)
  change originalModuleHomSection j V =
    (show Γ(X, V) from j.app V (M.presheaf.map (homOfLE hVU).op ξ)) •
      ((dual M).presheaf.map (homOfLE hVU).op (dualFrame ξ hξ)) at h
  have hn := ConcreteCategory.congr_hom
    (j.mapPresheaf.naturality (homOfLE hVU).op) ξ
  change j.app V (M.presheaf.map (homOfLE hVU).op ξ) =
    X.presheaf.map (homOfLE hVU).op (j.app U ξ) at hn
  rw [hn] at h
  exact h

/-- On the original frame open, its genuine inclusion coefficient is the
coefficient of the canonical dual section. -/
theorem originalMorphismDualSection_eq_smul
    (j : M ⟶ SheafOfModules.unit X.ringCatSheaf)
    (ξ : Γ(M, U)) (hξ : IsFrameOn ξ U) :
    originalModuleHomSection j U = (show Γ(X, U) from j.app U ξ) • dualFrame ξ hξ := by
  have h := originalMorphismDualSection_eq_smul_restrict j ξ hξ
    (V := U) le_rfl
  have hr : X.presheaf.map (homOfLE (le_refl U)).op (j.app U ξ) = j.app U ξ := by
    change X.presheaf.map (𝟙 (op U)) (j.app U ξ) = j.app U ξ
    exact ConcreteCategory.congr_hom (X.presheaf.map_id (op U)) (j.app U ξ)
  have hd : (dual M).presheaf.map (homOfLE (le_refl U)).op
      (dualFrame ξ hξ) = dualFrame ξ hξ := by
    change (dual M).presheaf.map (𝟙 (op U)) (dualFrame ξ hξ) = dualFrame ξ hξ
    exact ConcreteCategory.congr_hom ((dual M).presheaf.map_id (op U)) (dualFrame ξ hξ)
  rw [hr, hd] at h
  exact h

/-- Restricting the original section gives the same literal formula; this
retains its origin as one actual sheaf morphism. -/
theorem originalMorphismDualSection_restrict_eq_smul
    (j : M ⟶ SheafOfModules.unit X.ringCatSheaf)
    (ξ : Γ(M, U)) (hξ : IsFrameOn ξ U)
    {V : X.Opens} (hVU : V ≤ U) :
    (dual M).presheaf.map (homOfLE hVU).op (originalModuleHomSection j U) =
      (X.presheaf.map (homOfLE hVU).op (j.app U ξ)) •
        ((dual M).presheaf.map (homOfLE hVU).op (dualFrame ξ hξ)) := by
  change (localHom M (SheafOfModules.unit X.ringCatSheaf)).presheaf.map
    (homOfLE hVU).op (originalModuleHomSection j U) = _
  rw [originalModuleHomSection_restrict]
  exact originalMorphismDualSection_eq_smul_restrict j ξ hξ hVU

end ArithCoh.Archimedean.ThetaFamily
