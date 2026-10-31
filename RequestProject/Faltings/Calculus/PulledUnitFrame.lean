module

public import RequestProject.Faltings.Calculus.StructureSheafUnitMetric
public import RequestProject.Curves.FiniteAffineCover

/-!
# The canonical pulled-back unit in every genuine algebraic frame

The base-change isomorphism of the structure sheaf supplies a global
algebraic frame. Its unit is the previously constructed pulled-back section,
not an arbitrary nowhere-zero section. Every other genuine frame sends it
to a unit of the ring of regular functions, hence to a nonzero complex
number under every complex-valued evaluation.

This is the algebraic nonvanishing prerequisite for Faltings's canonical
scalar line metric. No Green kernel or scalar Laplacian is asserted here.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.Curves ArithCoh.Geom

namespace ArithCoh.Faltings.Calculus

/-- The actual structure-sheaf base-change isomorphism, evaluated on opens,
gives a global frame of the original pulled-back line. -/
def pulledStructureSheafGlobalFrame {X Y : Scheme.{0}} (f : X ⟶ Y) :
    ModuleTrivialOn ((Scheme.Modules.pullback f).obj
      (SheafOfModules.unit Y.ringCatSheaf)) ⊤ where
  e W _ := ((SheafOfModules.evaluation X.ringCatSheaf (op W)).mapIso
    (schemePullbackStructureSheafIso f)).toLinearEquiv
  res W W' _ h s :=
    PresheafOfModules.naturality_apply
      (schemePullbackStructureSheafIso f).hom.val (homOfLE h).op s

/-- In its canonical global frame, the genuine pulled-back unit has
coefficient one on every algebraic open. -/
theorem pulledStructureSheafGlobalFrame_unit
    {X Y : Scheme.{0}} (f : X ⟶ Y) (W : X.Opens) :
    (pulledStructureSheafGlobalFrame f).e W le_top
      ((pulledStructureSheafUnitSection f).val (op W)) = 1 := by
  have h := congrArg (fun s => s.val (op W))
    (pulledStructureSheafUnitSection_image f)
  exact h.trans (structureSheafUnitSection_eval X W)

/-- The unit section on each open is the inverse image of the literal
ring unit under the constructed global frame. -/
theorem pulledStructureSheafUnitSection_eq_frame_inv
    {X Y : Scheme.{0}} (f : X ⟶ Y) (W : X.Opens) :
    (pulledStructureSheafUnitSection f).val (op W) =
      ((pulledStructureSheafGlobalFrame f).e W le_top).symm 1 := by
  apply ((pulledStructureSheafGlobalFrame f).e W le_top).injective
  rw [pulledStructureSheafGlobalFrame_unit, LinearEquiv.apply_symm_apply]

/-- A linear automorphism of a ring as its own module sends one to a unit.
The inverse coefficient is furnished by its actual inverse map. -/
theorem linearEquiv_self_apply_one_isUnit {R : Type*} [CommRing R]
    (e : R ≃ₗ[R] R) : IsUnit (e 1) := by
  refine ⟨⟨e 1, e.symm 1, ?_, ?_⟩, rfl⟩
  · calc
      e 1 * e.symm 1 = e.symm 1 * e 1 := mul_comm _ _
      _ = e (e.symm 1 • (1 : R)) := (e.map_smul _ _).symm
      _ = 1 := by simp
  · calc
      e.symm 1 * e 1 = e (e.symm 1 • (1 : R)) := (e.map_smul _ _).symm
      _ = 1 := by simp

/-- The canonical pulled-back unit has an invertible coefficient in
every actual algebraic frame, on every subopen of its domain. -/
theorem pulledStructureSheafUnitSection_frame_isUnit
    {X Y : Scheme.{0}} (f : X ⟶ Y) {U : X.Opens}
    (A : ModuleTrivialOn ((Scheme.Modules.pullback f).obj
      (SheafOfModules.unit Y.ringCatSheaf)) U)
    (W : X.Opens) (hW : W ≤ U) :
    IsUnit (A.e W hW ((pulledStructureSheafUnitSection f).val (op W))) := by
  rw [pulledStructureSheafUnitSection_eq_frame_inv]
  exact linearEquiv_self_apply_one_isUnit
    (((pulledStructureSheafGlobalFrame f).e W le_top).symm.trans (A.e W hW))

/-- Actual complex-valued evaluation of each original frame coefficient
of the canonical pulled-back unit is nonzero. -/
theorem pulledStructureSheafUnitSection_frame_evaluation_ne_zero
    {X Y : Scheme.{0}} (f : X ⟶ Y) {U : X.Opens}
    (A : ModuleTrivialOn ((Scheme.Modules.pullback f).obj
      (SheafOfModules.unit Y.ringCatSheaf)) U)
    (W : X.Opens) (hW : W ≤ U) (ev : Γ(X, W) →+* ℂ) :
    ev (A.e W hW ((pulledStructureSheafUnitSection f).val (op W))) ≠ 0 := by
  exact ((pulledStructureSheafUnitSection_frame_isUnit f A W hW).map ev).ne_zero

end ArithCoh.Faltings.Calculus
