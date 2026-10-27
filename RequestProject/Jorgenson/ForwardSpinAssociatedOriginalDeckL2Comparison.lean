module

public import RequestProject.Jorgenson.ForwardSpinAssociatedBorelL2Unitary
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalOddL2
public import RequestProject.Jorgenson.ForwardSpinCoverDeckGeometricL2
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Tactic.Module

/-!
# J09d3b3a: identify BOTH independently constructed original physical deck L² unitaries

The new actual sign-section Hilbert unitary was constructed by a
measurable equivalence of the ACTUAL physical complex double cover
X_c and its original elliptic base with two Borel sheets.
It uses the direct physical deck-composition L² unitary derived
from the literal deck homeomorphism on X_c.

Earlier Jorgenson work independently constructed another true
physical deck L² unitary by conjugating translation on the
primitive-period Fourier torus through the separately constructed
Euclidean physical-cover measure-preserving homeomorphism.

These are the SAME geometric homeomorphism action. But equality on
the Hilbert L² classes must be PROVED, not inferred from the common
word "deck". This source identifies their L² representatives AE
from the actual period-homeomorphism diagram, the original
measure-preserving L² quotient, and the already proved
physical and torus deck composition AE formulas:

  old_originalCoverPhysicalDeckL2Equiv(f) =
      direct_originalSpinPhysicalDeckDirectL2Equiv(f).

Consequently the NEW directly defined deck-odd L² submodule
coincides with the ORIGINAL previously constructed
originalCoverPhysicalOddL2 submodule. Combining this with the
new independently constructed Borel geometric two-sheet section
isometry gives a true associated-sign-section Hilbert unitary

  ORIGINAL previously existing physical deck-odd L²
      ≃ₗᵢ[ℂ] genuine measurable associated-sign section L².

This is a nontrivial actual-geometric Hilbert identification
and is NOT based on postulating a Fourier spectrum or determinant.
The geometric first-order closed dbar graph can now be transported
along this source unitary in the NEXT iteration, followed by
constructing its genuine Hilbert adjoint and Kähler
factor-four scalar-Laplacian relation.

All new Lean proof code is UNCOMPILED SOURCE CANDIDATES.
No Lean/Lake compilation/tests/CI/Actions or new branch.
-/

@[expose] public noncomputable section

open MeasureTheory
open ArithCoh.Jorgenson.ForwardLpMeasureEquiv

namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance originalPhysicalDeckCompareMeasurable
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    MeasurableSpace (OriginalSpinPhysicalCover c a b hb) := borel _

local instance originalPhysicalDeckCompareBorel
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    BorelSpace (OriginalSpinPhysicalCover c a b hb) := ⟨rfl⟩

/-- The OLD original physical-cover deck L² unitary, independently
constructed via the true physical-cover-to-Fourier-torus unitary
and its actual half-turn translation, is AE pointwise composition
with the SAME literal physical complex quotient deck homeomorphism
used by the NEW direct geometric L² unitary. -/
theorem originalCoverPhysicalDeckL2_coeFn_originalGeometry
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : OriginalCoverPhysicalL2 c a b hb) :
    originalCoverPhysicalDeckL2Equiv c a b hb f =ᵐ[
      originalCoverPhysicalQuotientArea c a b hb]
      (fun x : OriginalSpinPhysicalCover c a b hb =>
        f (originalCoverPhysicalDeckHomeomorph c a b hb x)) := by
  let E := originalCoverPhysicalQuotientHomeomorph c a b hb
  let U := originalCoverPhysicalL2Equiv c a b hb
  let D := originalCoverDeckTorusL2Equiv c
  let g := U.symm f
  let μX := originalCoverPhysicalQuotientArea c a b hb
  let hE := originalCoverPhysicalQuotient_measurePreserving c a b hb
  let hEinverse := MeasurePreserving.symm E.toMeasurableEquiv hE
  let hDeck := originalCoverDeckTorus_measurePreserving c
  have hTop :
      originalCoverPhysicalDeckL2Equiv c a b hb f =
        U (D g) := by
    rfl
  have hU :=
    measureEquivL2_coeFn E.toMeasurableEquiv hE (D g)
  rw [show measureEquivL2 E.toMeasurableEquiv hE (D g) =
    originalCoverPhysicalDeckL2Equiv c a b hb f from hTop.symm] at hU
  have hDeckRep := originalCoverDeckTorusL2_coeFn c g
  have hDeckPhysical :=
    hE.quasiMeasurePreserving.ae hDeckRep
  have hgApply : U g = f := U.apply_symm_apply f
  have hGphys := measureEquivL2_coeFn E.toMeasurableEquiv hE g
  rw [show measureEquivL2 E.toMeasurableEquiv hE g = f from hgApply] at hGphys
  have hGtorus := hEinverse.quasiMeasurePreserving.ae hGphys
  have hGinv :
      g =ᵐ[Measure.pi (fun _ : Fin 2 =>
        (AddCircle.haarAddCircle : Measure UnitAddCircle))]
        (fun q => f (E.symm q)) := by
    filter_upwards [hGtorus] with q hq
    have h := hq
    rw [Function.comp_apply, E.toMeasurableEquiv.apply_symm_apply] at h
    exact h.symm
  have hQ : MeasurePreserving
      (fun x : OriginalSpinPhysicalCover c a b hb =>
        originalCoverDeckHalfTurn c + E x)
      μX (Measure.pi (fun _ : Fin 2 =>
        (AddCircle.haarAddCircle : Measure UnitAddCircle))) :=
    hDeck.comp hE
  have hGafterDeck :=
    hQ.quasiMeasurePreserving.ae hGinv
  filter_upwards [hU,hDeckPhysical,hGafterDeck] with x hx hy hz
  calc
    (originalCoverPhysicalDeckL2Equiv c a b hb f) x =
      (D g) (E x) := hx
    _ = g (originalCoverDeckHalfTurn c + E x) := hy
    _ = f (E.symm (originalCoverDeckHalfTurn c + E x)) := hz
    _ = f (originalCoverPhysicalDeckHomeomorph c a b hb x) := by
          rfl

/-- MAIN physical-deck COMPATIBILITY: the two independently
constructed genuine original Euclidean-cover deck Hilbert
unitaries are IDENTICAL, since both act by the same physical
complex-quotient homeomorphism on AE representatives. -/
theorem originalSpinPhysicalDeckDirectL2_eq_old
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    originalSpinPhysicalDeckDirectL2Equiv c a b hb =
      originalCoverPhysicalDeckL2Equiv c a b hb := by
  apply LinearIsometryEquiv.ext
  intro f
  apply Lp.ext
  have hDirect := originalSpinPhysicalDeckDirectL2_coeFn c a b hb f
  have hOld := originalCoverPhysicalDeckL2_coeFn_originalGeometry
    c a b hb f
  exact hDirect.trans hOld.symm

/-- Consequently the ACTUAL direct geometric deck-odd
L² submodule used for the Borel sign-section Hilbert
isometry is EXACTLY the ORIGINAL physical deck-odd
submodule built earlier via Euclidean Fourier-torus transport. -/
theorem originalSpinPhysicalDeckDirectOddL2_eq_original
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    originalSpinPhysicalDeckDirectOddL2 c a b hb =
      originalCoverPhysicalOddL2 c a b hb := by
  ext f
  change originalSpinPhysicalDeckDirectL2Equiv c a b hb f = -f ↔
    originalCoverPhysicalDeckL2Equiv c a b hb f = -f
  rw [originalSpinPhysicalDeckDirectL2_eq_old]

/-- REAL complex-linear isometry between the OLD original
physical deck-odd L² and the NEW direct geometric
deck-odd L² representations. The underlying element
is the SAME physical L² equivalence class; no Fourier
change of basis is inserted. -/
noncomputable def originalSpinOldDirectOddL2Equiv
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    originalCoverPhysicalOddL2 c a b hb ≃ₗᵢ[ℂ]
      originalSpinPhysicalDeckDirectOddL2 c a b hb where
  toFun f := ⟨f.val, by
    rw [originalSpinPhysicalDeckDirectOddL2_eq_original]
    exact f.property⟩
  invFun f := ⟨f.val, by
    rw [← originalSpinPhysicalDeckDirectOddL2_eq_original]
    exact f.property⟩
  left_inv f := by apply Subtype.ext; rfl
  right_inv f := by apply Subtype.ext; rfl
  map_add' f g := by apply Subtype.ext; rfl
  map_smul' r f := by apply Subtype.ext; rfl
  norm_map' f := rfl

/-- FINAL J09d3b3a SOURCE ENDPOINT:
an explicitly constructed COMPLEX LINEAR HILBERT UNITARY
from the previously existing actual physical-cover deck-odd
Euclidean-area L² space to the independently constructed
measurable original elliptic sign-associated section L² space.

Every resulting associated sign-section L² class has a genuine
Borel geometric line-section representative from the previous
module, and its norm is the independently constructed original
Hermitian fibre norm integrated over the original elliptic base.

Neither Hilbert isometry nor deck identification is installed as
an assumption. This does not yet prove the closed Dolbeault
Hilbert adjoint or the Quillen determinant-line frame. -/
noncomputable def originalSpinAssociatedSectionL2EquivOriginalPhysicalOdd
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    originalCoverPhysicalOddL2 c a b hb ≃ₗᵢ[ℂ]
      originalSpinAssociatedBorelSectionL2 c a b hb :=
  (originalSpinOldDirectOddL2Equiv c a b hb).trans
    (originalSpinAssociatedBorelSectionL2EquivPhysicalOdd c a b hb)

end ArithCoh.Jorgenson.ForwardFlatTorus
