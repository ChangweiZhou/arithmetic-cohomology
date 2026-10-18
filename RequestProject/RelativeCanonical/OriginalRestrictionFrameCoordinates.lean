import RequestProject.RelativeCanonical.OriginalFreeFrameProjectionNaturality

/-! The original over-site coordinates are the actual restriction-frame
coordinates, with only the canonical equality-of-open transports displayed. -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace ArithCoh.RelativeCanonical

variable {X : Scheme.{0}} {F : X.Modules} {U : X.Opens}

local instance (V : X.Opens) :
    HasWeakSheafify ((_root_.Opens.grothendieckTopology X).over V) AddCommGrpCat.{0} :=
  HasSheafify.isRightAdjoint
local instance (V : X.Opens) :
    ((_root_.Opens.grothendieckTopology X).over V).WEqualsLocallyBijective
      AddCommGrpCat.{0} := inferInstance

/-- Evaluate the old coordinates using the actual restriction frame.
The two displayed maps are inverse equality transports of the same open,
not additional comparison data. -/
theorem moduleRankFrameOfRestrictionIso_coordinate {n : ℕ}
    (t : F.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin n))
    (W : X.Opens) (hW : W ≤ U) (s : Γ(F, W)) (j : Fin n) :
    (moduleRankFrameOfRestrictionIso t).e W hW s j =
      X.presheaf.map
        ((U.overEquivalence.unitIso.hom.app (Over.mk (homOfLE hW))).left).op
        ((t.hom ≫ freeSheafProjection U.toScheme.ringCatSheaf n j).app
          (U.overEquivalence.functor.obj (Over.mk (homOfLE hW)))
          (F.presheaf.map
            ((U.overEquivalence.unitIso.inv.app (Over.mk (homOfLE hW))).left).op s)) := by
  change overFrameCoordinates (overFreeIsoOfRestrictIso t) W hW s j = _
  rw [overFrameCoordinates_apply]
  have hπ := congrArg
    (fun q => q.val.app (op (Over.mk (homOfLE hW))) s)
    (overFreeIsoOfRestrictIso_projection t j)
  exact hπ

end ArithCoh.RelativeCanonical
