import RequestProject.Archimedean.ComplexFibreCoordinateCotangentFrames
import RequestProject.Reuse.AnthropicKaehlerAffineRestriction
import RequestProject.Reuse.AnthropicModuleFrames

/-! Transfer the actual algebraic Kähler basis to its genuine module sheaf.
Accepted formally étale restriction and affine-section comparison supply
compatible bases on affine subopens; the accepted basis-to-frame theorem
then supplies a frame on every subopen. Frame coordinates are defined by
that proved unique representation and commute with actual restrictions. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.Archimedean.AffineSchemePoint

namespace ArithCoh.Archimedean

variable {X : Scheme} (f : X ⟶ Spec (CommRingCat.of ℂ))
  (U : X.Opens) (hU : IsAffineOpen U)
  (b : letI := affineSectionAlgebra f U
    Module.Basis (Fin 1) (X.presheaf.obj (Opposite.op U))
      (KaehlerDifferential ℂ (X.presheaf.obj (Opposite.op U))))

include hU in
/-- An actual rank-one Kähler basis on an affine open gives a frame of the
actual Kähler module sheaf on that entire open, including nonaffine subopens. -/
theorem affineKaehlerBasis_isFrameOn :
    Scheme.Modules.IsFrameOn (f.kaehlerToSections U (b 0)) U := by
  letI := affineSectionAlgebra f U
  apply Scheme.Modules.isFrameOn_of_forall_exists_basis_one f.kaehler
    (fun i => f.kaehlerToSections U (b i))
  intro V hVU hV
  letI := affineSectionAlgebra f V
  letI : Algebra (X.presheaf.obj (Opposite.op U)) (X.presheaf.obj (Opposite.op V)) :=
    (affineSectionRestriction hVU).hom.toAlgebra
  letI : IsScalarTower ℂ (X.presheaf.obj (Opposite.op U))
      (X.presheaf.obj (Opposite.op V)) :=
    IsScalarTower.of_algebraMap_eq fun t =>
      (congrArg (fun g => g.hom t) (affineSectionScalarMap_restrict f hVU)).symm
  obtain ⟨bV, hbV⟩ :=
    Scheme.Hom.exists_basis_kaehlerDifferential_map_of_isAffineOpen_le f hU hV hVU b
  let τ : (KaehlerDifferential ℂ (X.presheaf.obj (Opposite.op V))) ≃ₗ[
      X.presheaf.obj (Opposite.op V)]
      ((Scheme.Modules.presheaf f.kaehler).obj (Opposite.op V)) :=
    LinearEquiv.ofBijective (f.kaehlerToSectionsₗ V)
      (Scheme.Hom.kaehlerToSections_bijective_of_isAffineOpen f hV)
  refine ⟨bV.map τ, ?_⟩
  intro i
  rw [Module.Basis.map_apply, hbV]
  exact (AnthropicKaehlerSmoothBasis.res_toSh f hVU
    (show f.kaehlerPresheaf.obj (Opposite.op U) from b i)).symm

/-- The unique actual coefficient of a section in the proved sheaf frame. -/
def affineKaehlerFrameCoordinate (V : X.Opens) (hVU : V ≤ U)
    (s : (Scheme.Modules.presheaf f.kaehler).obj (Opposite.op V)) :
    X.presheaf.obj (Opposite.op V) :=
  Classical.choose ((affineKaehlerBasis_isFrameOn f U hU b).existsUnique hVU hVU s).exists

theorem affineKaehlerFrameCoordinate_smul (V : X.Opens) (hVU : V ≤ U)
    (s : (Scheme.Modules.presheaf f.kaehler).obj (Opposite.op V)) :
    affineKaehlerFrameCoordinate f U hU b V hVU s •
      f.kaehler.presheaf.map (homOfLE hVU).op (f.kaehlerToSections U (b 0)) = s :=
  Classical.choose_spec ((affineKaehlerBasis_isFrameOn f U hU b).existsUnique hVU hVU s).exists

/-- These frame coordinates commute with every actual restriction of opens. -/
theorem affineKaehlerFrameCoordinate_restrict
    (V W : X.Opens) (hVU : V ≤ U) (hWV : W ≤ V)
    (s : (Scheme.Modules.presheaf f.kaehler).obj (Opposite.op V)) :
    affineSectionRestriction hWV (affineKaehlerFrameCoordinate f U hU b V hVU s) =
      affineKaehlerFrameCoordinate f U hU b W (hWV.trans hVU)
        (f.kaehler.presheaf.map (homOfLE hWV).op s) := by
  apply ((affineKaehlerBasis_isFrameOn f U hU b).bijective
    (hWV.trans hVU) (hWV.trans hVU)).1
  have h := congrArg (f.kaehler.presheaf.map (homOfLE hWV).op)
    (affineKaehlerFrameCoordinate_smul f U hU b V hVU s)
  have h' : affineSectionRestriction hWV (affineKaehlerFrameCoordinate f U hU b V hVU s) •
      f.kaehler.presheaf.map (homOfLE (hWV.trans hVU)).op
        (f.kaehlerToSections U (b 0)) =
      f.kaehler.presheaf.map (homOfLE hWV).op s := by
    simpa only [Scheme.Modules.map_smul, Scheme.Modules.RGlue.res_res,
      affineSectionRestriction] using h
  exact h'.trans (affineKaehlerFrameCoordinate_smul f U hU b W
    (hWV.trans hVU) (f.kaehler.presheaf.map (homOfLE hWV).op s)).symm

/-- At the original affine open, the sheaf-frame coordinate agrees with
the original algebraic Kähler basis coordinate. -/
theorem affineKaehlerFrameCoordinate_toSections
    (v : letI := affineSectionAlgebra f U
      KaehlerDifferential ℂ (X.presheaf.obj (Opposite.op U))) :
    affineKaehlerFrameCoordinate f U hU b U le_rfl (f.kaehlerToSections U v) =
      b.repr v 0 := by
  letI := affineSectionAlgebra f U
  apply ((affineKaehlerBasis_isFrameOn f U hU b).bijective
    (le_refl U) (le_refl U)).1
  have h := congrArg (f.kaehlerToSections U) (rankOne_coordinate_smul b v)
  have h' : (b.repr v 0) • f.kaehlerToSections U (b 0) = f.kaehlerToSections U v :=
    ((f.kaehlerToSectionsₗ U).map_smul (b.repr v 0) (b 0)).symm.trans h
  have hc := affineKaehlerFrameCoordinate_smul f U hU b U le_rfl (f.kaehlerToSections U v)
  have hid : f.kaehler.presheaf.map (homOfLE (le_refl U)).op
      (f.kaehlerToSections U (b 0)) = f.kaehlerToSections U (b 0) := by
    change f.kaehler.presheaf.map (𝟙 (Opposite.op U)) _ = _
    exact congrArg
      (fun g : (Scheme.Modules.presheaf f.kaehler).obj (Opposite.op U) ⟶
          (Scheme.Modules.presheaf f.kaehler).obj (Opposite.op U) =>
        g (f.kaehlerToSections U (b 0)))
      ((Scheme.Modules.presheaf f.kaehler).map_id (Opposite.op U))
  exact hc.trans (h'.symm.trans (congrArg (fun s => (b.repr v 0) • s) hid.symm))

end ArithCoh.Archimedean
