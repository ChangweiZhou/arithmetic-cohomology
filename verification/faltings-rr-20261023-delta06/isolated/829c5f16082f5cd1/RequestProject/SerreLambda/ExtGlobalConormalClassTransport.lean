module

public import RequestProject.SerreLambda.ExtGlobalConormalCoordinates

/-! A section-level equation for the original class definition, and its
transport through an abstract chart. The concrete chart is never unfolded. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

universe u

/-- The named class section is the original unit on the original ideal
section. This equation is checked before applying any chart comparison. -/
theorem immersionConormalClassSection_eq_unit {X Y : Scheme.{u}}
    (i : X ⟶ Y) (U : Y.Opens) (x : RingHom.ker (i.app U).hom) :
    immersionConormalClassSection i U x =
      ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
        (immersionIdealSheaf i)).app U ((idealSectionsIso i U).inv x) := rfl

/-- Transport a section equation through the original abstract affine
section comparison and original abstract chart isomorphism. -/
theorem affineChartGenerator_transport {X Y : Scheme.{u}}
    (i : X ⟶ Y) (U : Y.Opens) (hV : IsAffineOpen (i ⁻¹ᵁ U))
    (F : X.Modules) (P : (Spec Γ(X, i ⁻¹ᵁ U)).Modules)
    (e : F.restrict hV.fromSpec ≅ P)
    (s : Γ(F, i ⁻¹ᵁ U)) {t : Γ(F, i ⁻¹ᵁ U)} (z : Γ(P, ⊤))
    (hraw : e.hom.app ⊤ ((affineSpecSectionsIso F (i ⁻¹ᵁ U) hV).inv t) = z)
    (hs : s = t) :
    e.hom.app ⊤ ((affineSpecSectionsIso F (i ⁻¹ᵁ U) hV).inv s) = z :=
  (congrArg
    (fun q : Γ(F, i ⁻¹ᵁ U) =>
      e.hom.app ⊤ ((affineSpecSectionsIso F (i ⁻¹ᵁ U) hV).inv q)) hs).trans hraw

end ArithCoh.SerreLambda
