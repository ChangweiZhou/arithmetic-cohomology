module

public import RequestProject.Jorgenson.ForwardSpinAssociatedOpenQuotient
public import RequestProject.Jorgenson.ForwardSpinAssociatedLocalFrames
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.FiberBundle.Trivialization
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Tactic.FunProp

/-!
# J09d2c4: the FIRST PHYSICAL covering sheet is a true OPEN EMBEDDING

The original complex-period physical cover P_c : X_c -> B has an
ACTUAL Bool-labelled local covering trivialization t_y over the
open set U_y of the original base C/(Z+tau Z).  Its first (false)
sheet is not just a continuous global choice; it is the image
of a genuine OPEN part of the physical covering quotient:

  S_y := t_y.source ∩ t_y⁻¹(U_y × {false}) ⊆ X_c.

Because t_y is an OpenPartialHomeomorph and Bool is discrete,
S_y is OPEN in the ORIGINAL physical covering topology.

The actual local section sheet_false: U_y -> S_y is a HOMEOMORPHISM:
its inverse is the literal ORIGINAL covering P_c, and the
identities follow from t_y.apply_symm_apply and
t_y.symm_apply_mk_proj. No inverse-continuity hypothesis occurs.

Consequently sheet_false: U_y -> X_c is an OPEN EMBEDDING.
Its product with id_ℂ is an OPEN map, and composing it with the
independently proved OPEN original deck-sign quotient map

  (x,v) -> [x,v]

shows that the ACTUAL associated sign-line local-frame map

  F_y : U_y×ℂ -> E_c,
  (z,v) -> [sheet_false(z),v]

is OPEN as well as CONTINUOUS. It was independently proved to
be bijective on each original fibre in the previous iteration.
The next file packages its restriction to E_c over U_y as an
actual HOMEOMORPHISM, finishing the inverse-continuity gap.

Source only, no Lean/Lake compilation, tests, CI or new branch.
-/

@[expose] public noncomputable section

open Set Topology Bundle

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- Genuine open first-sheet sector of the ORIGINAL physical
two-fold covering, cut out by the ACTUAL Bool covering chart. -/
def originalSpinPhysicalFirstSheetOpenSet
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    Set (OriginalSpinPhysicalCover c a b hb) :=
  let t := originalSpinPhysicalTwoSheetTrivialization c a b hb y
  t.source ∩ t ⁻¹' (t.baseSet ×ˢ ({false} : Set Bool))

/-- The original geometric first-sheet sector is OPEN because
the physical covering local chart is an OpenPartialHomeomorph
and {false} is open in the discrete TWO-element fibre. -/
theorem originalSpinPhysicalFirstSheetOpenSet_isOpen
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    IsOpen (originalSpinPhysicalFirstSheetOpenSet c a b hb y) := by
  let t := originalSpinPhysicalTwoSheetTrivialization c a b hb y
  have hbool : IsOpen ({false} : Set Bool) :=
    isOpen_discrete _
  have htarget : IsOpen (t.baseSet ×ˢ ({false} : Set Bool)) :=
    t.open_baseSet.prod hbool
  exact t.toOpenPartialHomeomorph.isOpen_inter_preimage htarget

/-- Exact original physical first-sheet homeomorphism onto
the OPEN subset S_y of the physical covering quotient. Its
inverse is the genuine cover-to-base map restricted to S_y. -/
noncomputable def originalSpinPhysicalFirstSheetHomeomorph
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    {z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinCoverFrameBase c a b hb y} ≃ₜ
    {x : OriginalSpinPhysicalCover c a b hb //
      x ∈ originalSpinPhysicalFirstSheetOpenSet c a b hb y} := by
  let t := originalSpinPhysicalTwoSheetTrivialization c a b hb y
  let F := originalSpinPhysicalLocalSheet c a b hb y false
  refine
    { toFun := fun z =>
        ⟨F z,?_⟩
      invFun := fun x =>
        ⟨originalCoverPhysicalToBaseHom c a b hb x.val,?_⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · have ht := t.apply_symm_apply' (x := false) z.property
    have hs :
        (F z : OriginalSpinPhysicalCover c a b hb) ∈ t.source :=
      t.map_target ((t.mem_target).mpr z.property)
    refine ⟨hs,?_⟩
    change t (t.toOpenPartialHomeomorph.symm (z.val, false)) ∈
      t.baseSet ×ˢ ({false} : Set Bool)
    rw [ht]
    exact ⟨z.property,rfl⟩
  · exact (t.mem_source.mp x.property.1)
  · intro z
    apply Subtype.ext
    exact originalSpinPhysicalLocalSheet_over c a b hb y false z
  · intro x
    apply Subtype.ext
    have hx : x.val ∈ t.source := x.property.1
    have hlabel : (t x.val).2 = false := x.property.2.2
    have h := t.symm_apply_mk_proj hx
    change t.toOpenPartialHomeomorph.symm
      (originalCoverPhysicalToBaseHom c a b hb x.val,(t x.val).2) =
        x.val at h
    rw [hlabel] at h
    exact h
  · exact Continuous.subtype_mk F.continuous _
  · exact Continuous.subtype_mk
      ((originalCoverPhysicalToBaseHom_continuous c a b hb).comp
        continuous_subtype_val) _

/-- Unlike an arbitrary continuous local section, the actual
first physical covering sheet is an OPEN MAP into the entire
physical complex quotient, since its image is a proved open
covering-sheet sector. -/
theorem originalSpinPhysicalLocalFirstSheet_isOpenMap
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    IsOpenMap (originalSpinPhysicalLocalSheet c a b hb y false) := by
  let e := originalSpinPhysicalFirstSheetHomeomorph c a b hb y
  have h := (originalSpinPhysicalFirstSheetOpenSet_isOpen
      c a b hb y).isOpenMap_subtype_val.comp e.isOpenMap
  exact h

/-- A true product of the original open first covering sheet
with the original complex fibre stays OPEN in X_cover×ℂ. -/
theorem originalSpinPhysicalFirstSheetProduct_isOpenMap
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    IsOpenMap (fun p :
      {z : OriginalSpinGeometricBase a b hb //
        z ∈ originalSpinCoverFrameBase c a b hb y} × ℂ =>
        (originalSpinPhysicalLocalSheet c a b hb y false p.1,p.2)) := by
  simpa only [Prod.map_apply,id_eq] using
    (originalSpinPhysicalLocalFirstSheet_isOpenMap c a b hb y).prodMap
      (IsOpenMap.id (X := ℂ))

/-- MAIN SOURCE-LEVEL INVERSE-CONTINUITY INPUT: the actual
associated sign-line local frame F_y from U_y×ℂ is an OPEN
MAP into the full canonical associated-sign quotient total
space, not just continuous and fibrewise bijective.
The proof composes two genuine original-object open maps. -/
theorem originalSpinAssociatedLocalFrame_isOpenMap
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    IsOpenMap (originalSpinAssociatedLocalFrame c a b hb y) := by
  have hopen :=
    (originalSpinAssociatedClassMap_isOpenMap c a b hb).comp
      (originalSpinPhysicalFirstSheetProduct_isOpenMap c a b hb y)
  exact hopen

end ArithCoh.Jorgenson.ForwardFlatTorus
