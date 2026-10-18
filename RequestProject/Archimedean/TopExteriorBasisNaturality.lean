module

public import RequestProject.Archimedean.TopExteriorBasisCoordinate
public import RequestProject.Reuse.AnthropicPresheafExteriorPower

@[expose] public section

/-! Coordinates on the genuine top exterior power commute with restrictions
whenever the actual bases do. No global frame is assumed. -/

noncomputable section
open CategoryTheory
namespace ArithCoh.Archimedean

universe u
variable {C : Type*} [Category C] (R : Cᵒᵖ ⥤ CommRingCat.{u})
  (M : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)) (n : ℕ)

 theorem topExteriorBasisCoordinate_naturality {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (bX : Module.Basis (Fin n) (R.obj X) (M.obj X))
    (bY : Module.Basis (Fin n) (R.obj Y) (M.obj Y))
    (hb : ∀ i, M.map f (bX i) = bY i)
    (x : ExteriorAlgebra.exteriorPower (R.obj X) n (M.obj X)) :
    topExteriorBasisCoordinate bY ((PresheafOfModules.exteriorPower n M).map f x) =
      R.map f (topExteriorBasisCoordinate bX x) := by
  obtain ⟨r, rfl⟩ := (topExteriorBasisCoordinate bX).symm.surjective x
  rw [LinearEquiv.apply_symm_apply]
  change topExteriorBasisCoordinate bY
    ((PresheafOfModules.exteriorPower n M).map f
      (r • exteriorPower.ιMulti (R.obj X) n bX)) = R.map f r
  rw [PresheafOfModules.map_smul, PresheafOfModules.exteriorPower_map_ιMulti]
  have hB : (fun i => M.map f (bX i)) = bY := funext hb
  rw [hB]
  change topExteriorBasisCoordinate bY
    ((R.map f r) • exteriorPower.ιMulti (R.obj Y) n bY) = R.map f r
  rw [map_smul, topExteriorBasisCoordinate_wedge, smul_eq_mul, mul_one]

end ArithCoh.Archimedean
