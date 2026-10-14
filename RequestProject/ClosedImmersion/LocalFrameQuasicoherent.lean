module

public import RequestProject.ClosedImmersion.CoherenceDescent

/-! Quasicoherence from the original local rank-one restriction isomorphisms.
The cover and every local presentation are constructed from the given frames;
no finite atlas, cohomology vanishing or section exactness is assumed. -/

@[expose] public section
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace ArithCoh.ClosedImmersion

local instance (X : Scheme.{u}) :
    HasWeakSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

local instance (X : Scheme.{u}) (U : X.Opens) :
    HasWeakSheafify ((_root_.Opens.grothendieckTopology X).over U) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

/-- Genuine local rank-one frames give an actual quasicoherent presentation
on the point-indexed open cover, without a compactness hypothesis. -/
theorem isQuasicoherent_of_localRankOneFrames {X : Scheme.{u}} (N : X.Modules)
    (hN : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty (N.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)) :
    N.IsQuasicoherent := by
  classical
  choose U hx e using hN
  let t (x : X) := Classical.choice (e x)
  let P (x : X) : SheafOfModules.Presentation.{u} (N.restrict (U x).ι) :=
    SheafOfModules.Presentation.of_isIso.{u, u, u} (t x).inv
      (SheafOfModules.presentationUnit (R := (U x).toScheme.ringCatSheaf))
  let D : SheafOfModules.QuasicoherentData.{u, u, u, u} N :=
    { I := X
      X := U
      coversTop := (Opens.coversTop_iff U).mpr (by
        apply top_unique
        intro x _
        exact Opens.mem_iSup.mpr ⟨x, hx x⟩)
      presentation x := Scheme.Modules.presentationOverOfRestrict N (U x) (P x) }
  exact D.isQuasicoherent

end ArithCoh.ClosedImmersion
