import RequestProject.RelativeCanonical.OriginalPullbackTopSection
import RequestProject.Archimedean.OriginalPullbackUnitNaturality

/-! Composition normalization for actual original sections. Both sides use
only the genuine pullback adjunction units and their restriction maps. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.RelativeCanonical

variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules)

/-- The canonical composition comparison sends the direct adjunction-unit
section to its two successive actual pullbacks. -/
theorem pullbackComp_unit_section (U : Z.Opens) (s : Γ(M,U)) :
    ((Scheme.Modules.pullbackComp f g).inv.app M).app ((f ≫ g) ⁻¹ᵁ U)
      (((Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).unit.app M).app U s) =
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
      ((Scheme.Modules.pullback g).obj M)).app (g ⁻¹ᵁ U)
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).app U s) := by
  exact congrArg
    (fun q : M ⟶ (Scheme.Modules.pushforward (f ≫ g)).obj
      ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M)) => q.app U s)
    (ArithCoh.Archimedean.originalPullbackComp_unit f g M)

/-- Naturality of the actual pullback unit, before restricting its target
section to the whole source. -/
theorem pullbackUnit_restrict {V U : Y.Opens} (h : V ≤ U)
    (N : Y.Modules) (s : Γ(N,U)) :
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app V
      (N.presheaf.map (homOfLE h).op s) =
    ((Scheme.Modules.pullback f).obj N).presheaf.map
      ((Opens.map f.base).map (homOfLE h)).op
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app U s) := by
  exact (congrArg (fun q => q s)
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).mapPresheaf.naturality
      (homOfLE h).op))

/-- A section pulled to the full source of a composite is the successive
pullback of the same section, under the canonical comparison. -/
theorem pullbackSectionTop_comp (U : Z.Opens) (hU : ⊤ ≤ g ⁻¹ᵁ U)
    (hfg : ⊤ ≤ (f ≫ g) ⁻¹ᵁ U) (s : Γ(M,U)) :
    ((Scheme.Modules.pullbackComp f g).inv.app M).app ⊤
      (pullbackSectionTop (f ≫ g) M U hfg s) =
    pullbackSectionTop f ((Scheme.Modules.pullback g).obj M) ⊤
      (by simp only [Scheme.Hom.preimage_top]; exact le_rfl)
      (pullbackSectionTop g M U hU s) := by
  rw [pullbackProjection_sectionTop, pullbackComp_unit_section]
  unfold pullbackSectionTop
  rw [pullbackUnit_restrict]
  change _ =
    (((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M)).presheaf.map
      (homOfLE _).op ≫
     ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M)).presheaf.map
      (homOfLE _).op) _
  rw [← Functor.map_comp]
  congr 2

end ArithCoh.RelativeCanonical
