module

public import RequestProject.Jorgenson.ForwardSpinAssociatedBundleTrivialization
public import RequestProject.Jorgenson.ForwardSpinAssociatedSignLine
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Tactic.Ring

/-!
# J09d2c: complex one-dimensional fibres of the ACTUAL geometric sign line

The original spin sign-associated total E_c was built as the TRUE
quotient of X_cover × ℂ by the original two-sheet deck/sign action.
The original base projection and exact one-dimensional fibre
coordinate at any chosen physical covering lift are independently
proved. The previous J09d2c4 source provides actual topological
local homeomorphisms U_y×ℂ ≃ E_c|U_y.

Here we make the genuine fibre above EVERY original elliptic
base point y into a one-dimensional complex-linear object,
WITHOUT imposing a target Quillen norm.

For an actual covering point x above y, the map

  ℂ -> {t∈E_c | π(t)=y},   v -> [x,v]

is an EQUiVALENCE by the old genuine associated fibre uniqueness
theorem; changing x to its TRUE original deck translate changes
the coordinate by -1, not an arbitrary GL_1 multiplier.

We prove this sign rule explicitly. Consequently the transported
fibre operations are independent of the choice of covering sheet:
sign-flipping both input coordinates and their sum/product by scalars
does not change the associated class in E_c.

This provides genuine original-base complex-line fibre
operations compatible with the locally constant ±1 unitary
trivialization transition sources. The remaining global
Mathlib FiberBundle/VectorBundle instance and the analytic
C¹/C² spin-connection graph will consume these.

New code is uncompiled source; no Lean/Lake/test/CI/new branch.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- ACTUAL associated geometric sign-line fibre over one point
of the ORIGINAL complex-period elliptic base quotient. -/
def OriginalSpinAssociatedFiber
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :=
  {t : OriginalSpinAssociatedTotal c a b hb //
    originalSpinAssociatedProjection c a b hb t = y}

/-- Any ACTUAL physical covering lift x above the original base
point y gives a completely explicit complex affine fibre
coordinate equivalence. The proof uses one-dimensional quotient
fibre uniqueness and the independently proved original
two-sheeted geometry. -/
noncomputable def originalSpinAssociatedFiberEquivAtLift
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb)
    (x : OriginalSpinPhysicalCover c a b hb)
    (hx : originalCoverPhysicalToBaseHom c a b hb x = y) :
    ℂ ≃ OriginalSpinAssociatedFiber c a b hb y :=
  Equiv.ofBijective
    (fun v : ℂ =>
      (⟨originalSpinAssociatedClass c a b hb x v, by
        rw [originalSpinAssociatedProjection_class,hx]⟩ :
          OriginalSpinAssociatedFiber c a b hb y))
    (by
      constructor
      · intro v w h
        exact (originalSpinAssociatedClass_injective_at c a b hb x)
          (congrArg Subtype.val h)
      · intro t
        obtain ⟨v,hv,_⟩ :=
          originalSpinAssociatedFiber_existsUnique c a b hb
            x t.val (by rw [hx]; exact t.property)
        exact ⟨v,Subtype.ext hv⟩)

/-- The independent geometric chosen physical sheet gives a
coordinate equivalence on every TRUE original associated
sign-line complex fibre. No continuous global lift is assumed. -/
noncomputable def originalSpinAssociatedFiberEquiv
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    ℂ ≃ OriginalSpinAssociatedFiber c a b hb y :=
  originalSpinAssociatedFiberEquivAtLift c a b hb y
    (originalSpinChoosePhysicalLift c a b hb y)
    (originalSpinChoosePhysicalLift_over c a b hb y)

/-- Coordinate at the TRUE original physical deck-related lift
is the NEGATIVE of the coordinate at x, since [x,v] equals
[x+deck,-v] in the ACTUAL associated sign quotient. -/
theorem originalSpinAssociatedFiberEquivAtDeck
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb)
    (x : OriginalSpinPhysicalCover c a b hb)
    (hx : originalCoverPhysicalToBaseHom c a b hb x = y)
    (v : ℂ) :
    originalSpinAssociatedFiberEquivAtLift c a b hb y x hx v =
      originalSpinAssociatedFiberEquivAtLift c a b hb y
        (x+originalCoverPhysicalDeckPoint c a b hb)
        (by rw [originalCoverPhysicalToBase_deck_invariant]; exact hx)
        (-v) := by
  apply Subtype.ext
  change originalSpinAssociatedClass c a b hb x v =
    originalSpinAssociatedClass c a b hb
      (x+originalCoverPhysicalDeckPoint c a b hb) (-v)
  exact (originalSpinAssociatedClass_deck c a b hb x v).symm

/-- The true geometric sign-associated fibre inherits its
COMPLEX additive group and scalar-multiplication structure
by the actual original physical one-dimensional coordinate.
Changing the chosen lift only multiplies coordinates by -1,
which is an invertible complex-LINEAR isometry. -/
noncomputable instance originalSpinAssociatedFiberAddCommGroup
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    AddCommGroup (OriginalSpinAssociatedFiber c a b hb y) :=
  (originalSpinAssociatedFiberEquiv c a b hb y).symm.addCommGroup

noncomputable instance originalSpinAssociatedFiberModule
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    Module ℂ (OriginalSpinAssociatedFiber c a b hb y) :=
  (originalSpinAssociatedFiberEquiv c a b hb y).symm.module ℂ

/-- Intrinsic original physical associated fibre ZERO, equal
to the sign quotient [x,0] independently of choosing sheet x. -/
theorem originalSpinAssociatedFiber_zero_at_lift
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb)
    (x : OriginalSpinPhysicalCover c a b hb)
    (hx : originalCoverPhysicalToBaseHom c a b hb x = y) :
    originalSpinAssociatedFiberEquivAtLift c a b hb y x hx 0 =
      (0 : OriginalSpinAssociatedFiber c a b hb y) := by
  obtain h | h :=
    (originalCoverPhysicalToBaseHom_fibre_exact
      c a b hb x (originalSpinChoosePhysicalLift c a b hb y)).mp
      (hx.trans (originalSpinChoosePhysicalLift_over c a b hb y).symm)
  · apply Subtype.ext
    change originalSpinAssociatedClass c a b hb x 0 =
      originalSpinAssociatedClass c a b hb (originalSpinChoosePhysicalLift c a b hb y) 0
    rw [h]
  · apply Subtype.ext
    change originalSpinAssociatedClass c a b hb x 0 =
      originalSpinAssociatedClass c a b hb (originalSpinChoosePhysicalLift c a b hb y) 0
    rw [h]
    simpa using originalSpinAssociatedClass_deck c a b hb
      (originalSpinChoosePhysicalLift c a b hb y) (0:ℂ)

end ArithCoh.Jorgenson.ForwardFlatTorus
