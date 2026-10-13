module

public import RequestProject.Jorgenson.ForwardSpinAssociatedDependentFiberBundle
public import RequestProject.Jorgenson.ForwardSpinAssociatedFiberModule
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.LinearAlgebra.Basic
public import Mathlib.Tactic.Ring

/-!
# J09d2c5 — intrinsic complex linearity in EVERY original physical lift

The true original sign-associated fibre E_y is a complex
one-dimensional vector space, previously transported from ℂ
along a (possibly noncontinuous) chosen physical covering lift
x_y. To prove a Mathlib VectorBundle structure, one must show
that every ACTUAL local physical covering sheet also provides
a complex-LINEAR coordinate; the choice made to transfer the
fibre operations cannot secretly affect the linear structure.

Here the old exact two-sheet fibre theorem shows that a second
lift x is either the chosen x_y or x_y+δ. The latter case is
covered by the OLD proved sign-associated relation

     [x_y,v] = [x_y+δ,-v].

The two coordinate systems differ only by the complex-LINEAR
unitary map v ↦ -v. The resulting old original associated
complex fibre operations are therefore intrinsically
independent of which physical sheet supplies the coordinate.

This source gives explicit add/smul compatibility for the
associated quotient class at ANY genuine covering lift and
constructs a LinearEquiv ℂ between ℂ and the actual original
geometric associated fibre. It is not a presupposed
VectorBundle instance, only its required fibrewise-linear
producer.

No Lean/Lake compilation, tests, CI or new branches.
UNCOMPILED source-level theorem candidates only.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- The independently constructed complex-vector-space
structure on a fibre is the one transferred from the original
chosen covering lift coordinate; this map is therefore
a complex linear equivalence. -/
noncomputable def originalSpinAssociatedChosenFiberLinearEquiv
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    ℂ ≃ₗ[ℂ] OriginalSpinAssociatedFiber c a b hb y :=
  ((originalSpinAssociatedFiberEquiv c a b hb y).symm.linearEquiv ℂ).symm

/-- Every different physical cover lift above a fixed ORIGINAL
base point is exactly the chosen sheet or the nontrivial
deck translate of that chosen sheet. -/
theorem originalSpinAssociatedLift_eq_chosen_or_deck
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb)
    (x : OriginalSpinPhysicalCover c a b hb)
    (hx : originalCoverPhysicalToBaseHom c a b hb x = y) :
    x = originalSpinChoosePhysicalLift c a b hb y ∨
    x = originalSpinChoosePhysicalLift c a b hb y +
      originalCoverPhysicalDeckPoint c a b hb := by
  apply (originalCoverPhysicalToBaseHom_fibre_exact c a b hb
    x (originalSpinChoosePhysicalLift c a b hb y)).mp
  rw [hx,originalSpinChoosePhysicalLift_over]

/-- Every actual original lift has either the identity
coordinate change to the chosen complex fibre coordinate
or precisely the sign -1. There is NO arbitrary GL_1
gauge factor in the original physical double cover. -/
theorem originalSpinAssociatedFiberAtLift_eq_chosen_or_neg
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb)
    (x : OriginalSpinPhysicalCover c a b hb)
    (hx : originalCoverPhysicalToBaseHom c a b hb x = y) :
    (∀ v : ℂ,
      originalSpinAssociatedFiberEquivAtLift c a b hb y x hx v =
        originalSpinAssociatedFiberEquiv c a b hb y v) ∨
    (∀ v : ℂ,
      originalSpinAssociatedFiberEquivAtLift c a b hb y x hx v =
        originalSpinAssociatedFiberEquiv c a b hb y (-v)) := by
  rcases originalSpinAssociatedLift_eq_chosen_or_deck
    c a b hb y x hx with hsame | hdeck
  · left
    intro v
    apply Subtype.ext
    simp only [originalSpinAssociatedFiberEquivAtLift,
      originalSpinAssociatedFiberEquiv,hsame]
  · right
    intro v
    have h := originalSpinAssociatedFiberEquivAtDeck
      c a b hb y (originalSpinChoosePhysicalLift c a b hb y)
      (originalSpinChoosePhysicalLift_over c a b hb y) (-v)
    apply Subtype.ext
    simpa only [neg_neg, hdeck,originalSpinAssociatedFiberEquiv]
      using h.symm

/-- Any original physical covering lift supplies a COMPLEX
additive fibre coordinate map, because its difference
from the globally chosen one is either identity or -identity. -/
theorem originalSpinAssociatedFiberAtLift_map_add
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb)
    (x : OriginalSpinPhysicalCover c a b hb)
    (hx : originalCoverPhysicalToBaseHom c a b hb x = y)
    (v w : ℂ) :
    originalSpinAssociatedFiberEquivAtLift c a b hb y x hx (v+w) =
      originalSpinAssociatedFiberEquivAtLift c a b hb y x hx v +
      originalSpinAssociatedFiberEquivAtLift c a b hb y x hx w := by
  let L := originalSpinAssociatedChosenFiberLinearEquiv c a b hb y
  rcases originalSpinAssociatedFiberAtLift_eq_chosen_or_neg
    c a b hb y x hx with h | h
  · rw [h (v+w),h v,h w]
    exact L.map_add v w
  · rw [h (v+w),h v,h w]
    have hneg : -(v+w)=-v+ -w := by ring
    rw [hneg]
    exact L.map_add (-v) (-w)

/-- The same genuine associated covering-lift coordinate
is COMPLEX homogeneous; a deck shift acts by the genuine
scalar -1, which commutes with every complex scalar. -/
theorem originalSpinAssociatedFiberAtLift_map_smul
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb)
    (x : OriginalSpinPhysicalCover c a b hb)
    (hx : originalCoverPhysicalToBaseHom c a b hb x = y)
    (r v : ℂ) :
    originalSpinAssociatedFiberEquivAtLift c a b hb y x hx (r • v) =
      r • originalSpinAssociatedFiberEquivAtLift c a b hb y x hx v := by
  let L := originalSpinAssociatedChosenFiberLinearEquiv c a b hb y
  rcases originalSpinAssociatedFiberAtLift_eq_chosen_or_neg
    c a b hb y x hx with h | h
  · rw [h (r • v),h v]
    exact L.map_smul r v
  · rw [h (r • v),h v]
    have hneg : -(r • v)=r • (-v) := by
      simp only [smul_eq_mul]
      ring
    rw [hneg]
    exact L.map_smul r (-v)

/-- A genuine original physical double-cover lift produces
an actual complex LINEAR equivalence of the one-dimensional
associated line fibre with ℂ. The inverse is used as the
local coordinate by the actual global VectorBundle atlas. -/
noncomputable def originalSpinAssociatedFiberLinearEquivAtLift
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb)
    (x : OriginalSpinPhysicalCover c a b hb)
    (hx : originalCoverPhysicalToBaseHom c a b hb x = y) :
    ℂ ≃ₗ[ℂ] OriginalSpinAssociatedFiber c a b hb y where
  toEquiv := originalSpinAssociatedFiberEquivAtLift c a b hb y x hx
  map_add' := originalSpinAssociatedFiberAtLift_map_add c a b hb y x hx
  map_smul' := originalSpinAssociatedFiberAtLift_map_smul c a b hb y x hx

end ArithCoh.Jorgenson.ForwardFlatTorus
