import RequestProject.Archimedean.ThetaFamily.OriginalRestrictedInclusion

/-! An actual global Cartier equation stays the same equation in the
restricted frame and under subsequent parameter pullback. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean.ThetaFamily
variable {X : Scheme.{0}} {M : X.Modules}

theorem originalRestrictedInclusion_globalEquation
    (j : M ⟶ SheafOfModules.unit X.ringCatSheaf)
    (U : X.Opens) (s : Γ(M, U)) (hs : Scheme.Modules.IsFrameOn s U)
    (H : Γ(X, ⊤))
    (hH : j.app U s = X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op H) :
    (originalRestrictedInclusion j U).app ⊤
      ((sectionFrameRestrictionUnitIso M U s hs).inv.app ⊤
        (1 : Γ(U.toScheme, ⊤))) = U.ι.appTop H := by
  rw [originalRestrictedInclusion_frame, hH, Scheme.Opens.ι_appIso]
  change X.presheaf.map (homOfLE (U.ι_image_le ⊤)).op
    (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op H) = U.ι.appTop H
  have hc : X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op ≫
      X.presheaf.map (homOfLE (U.ι_image_le ⊤)).op = U.ι.appTop := by
    rw [← Functor.map_comp]
    rfl
  exact ConcreteCategory.congr_hom hc H

/-- Pulling the actual framed inclusion evaluates the original global
Cartier equation through the same parameter morphism. -/
theorem originalPulledInclusion_globalEquation {Y : Scheme.{0}}
    (j : M ⟶ SheafOfModules.unit X.ringCatSheaf)
    (U : X.Opens) (s : Γ(M, U)) (hs : Scheme.Modules.IsFrameOn s U)
    (H : Γ(X, ⊤))
    (hH : j.app U s = X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op H)
    (f : Y ⟶ U.toScheme) :
    (originalPulledInclusion f (originalRestrictedInclusion j U)).app ⊤
      (originalFramedPullbackSection f (sectionFrameRestrictionUnitIso M U s hs)) =
      f.appTop (U.ι.appTop H) := by
  rw [originalPulledInclusion_frame,
    originalRestrictedInclusion_globalEquation j U s hs H hH]
  rfl

end ArithCoh.Archimedean.ThetaFamily
