module

public import RequestProject.ClosedImmersion.AffineQuasicoherent
public import RequestProject.ClosedImmersion.CoherenceDescent

@[expose] public section

/-! Restriction of actual quasicoherent module sheaves, isolated from unrelated
power-denominator results. The proof is adapted from
RequestProject/TwistGeneration/AffineDenominators.lean at arithmetic-cohomology
commit 123b6877b7e473b8701d36c5a635819bbdf3ed4b, with a distinct declaration name. -/

noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

local instance conormalRestrictionWeakSheafify (X : Scheme.{u}) :
    HasWeakSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint
local instance conormalRestrictionOverWeakSheafify (X : Scheme.{u}) (V : X.Opens) :
    HasWeakSheafify ((_root_.Opens.grothendieckTopology X).over V) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint
local instance conormalRestrictionOverLocallyBijective (X : Scheme.{u}) (V : X.Opens) :
    ((_root_.Opens.grothendieckTopology X).over V).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  inferInstance

namespace ArithCoh.Archimedean
/-- Open restriction preserves the actual local presentations defining quasicoherence. -/
theorem originalRestriction_isQuasicoherent {X Y : Scheme.{u}} (F : X.Modules)
    [F.IsQuasicoherent] (g : Y ⟶ X) [IsOpenImmersion g] :
    (F.restrict g).IsQuasicoherent := by
  obtain ⟨ι, V, P, hV, -⟩ := F.exists_isOpenCover_presentation
  let D : SheafOfModules.QuasicoherentData.{u, u, u, u} (F.restrict g) := {
    I := ι
    X := fun i ↦ g ⁻¹ᵁ V i
    coversTop := (Opens.coversTop_iff _).mpr (g.iSup_preimage_eq_top hV)
    presentation i := by
      let e : (F.restrict (V i).ι).restrict (g ∣_ V i) ≅
          (F.restrict g).restrict (g ⁻¹ᵁ V i).ι :=
        ((Scheme.Modules.restrictFunctorComp (g ∣_ V i) (V i).ι).app F).symm ≪≫
          (Scheme.Modules.restrictFunctorCongr (morphismRestrict_ι g (V i))).app F ≪≫
          (Scheme.Modules.restrictFunctorComp (g ⁻¹ᵁ V i).ι g).app F
      exact Scheme.Modules.presentationOverOfRestrict _ _
        (SheafOfModules.Presentation.of_isIso.{u, u, u} e.hom
          (Scheme.Modules.presentationRestrict (g ∣_ V i) (P i))) }
  exact D.isQuasicoherent

end ArithCoh.Archimedean
