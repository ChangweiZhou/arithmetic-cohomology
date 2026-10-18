module

public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalQuotient
public import RequestProject.Jorgenson.ForwardFlatTorusPeriodCell
public import RequestProject.Jorgenson.ForwardLpMeasureEquiv
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Actual PHYSICAL index-two covering area measure and geometric L² unitary

The previous module constructs the literal original covering quotient
by its two physical Euclidean primitive periods, NOT by definition
as the Fourier torus. This source puts the genuine normalized
Euclidean period-cell measure on that quotient:

  physicalPeriodMap(u,v)
   = L_c * flatPeriodCoordinate(tau'_c)(u,v),

where the three original lengths are L=2,1,2 and the physical
Jacobian/area factor is L² Im(tau'_c)=2b.

The normalized physical-cell measure is the PUSHFORWARD of
ordinary two-dimensional Lebesgue measure restricted to the
true parameter unit cell. Thus the normalization is geometrically
fixed at total mass one, not specified by an eta/Quillen target.

Projection of this literal Euclidean period-cell measure through
the actual physical covering quotient carries it to Haar via the
already proved coordinate-cell measure theorem. This constructs
an ACTUAL L² unitary for the original covering quotient.

The physical deck homeomorphism is proved equal on every original
complex-plane quotient point to translation by original period 1
(x/diagonal) or tau (y). Its L² action is the measure-preserving
pullback of that true geometric translation, not an abstract
Fourier-space sign operator.

Remaining separate cuts: original physical C²/closed Laplace graph,
the anti-invariant spin-section operator, and canonical Quillen
metric/zero-mode normalization.

The original physical measure and deck maps are constructed explicitly below.
-/

@[expose] public noncomputable section

open MeasureTheory
open ArithCoh.Jorgenson.ForwardLpMeasureEquiv

namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance originalCoverPhysicalCircleMeasure : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

/-- The ACTUAL physical Euclidean period parametrization of the
original two-sheeted cover, including its real length factor L. -/
def originalCoverPhysicalPeriodCoordinatePi
    (c : SpinDoubleCoverKind) (a b : ℝ) (v : Fin 2 → ℝ) : ℂ :=
  (originalCoverPhysicalLength c : ℂ) *
    flatPeriodCoordinatePi
      (ForwardElliptic.originalCoverReducedA c a)
      (ForwardElliptic.originalCoverReducedB c b) v

/-- Directly computed Jacobian determinant (in absolute value)
of the TRUE original physical covering Euclidean period cell.
It has area 2*b for ALL three original covers. -/
theorem originalCoverPhysicalJacobian_eq_area
    (c : SpinDoubleCoverKind) (b : ℝ) :
    (originalCoverPhysicalLength c)^2 *
      ForwardElliptic.originalCoverReducedB c b = 2*b := by
  cases c <;>
    simp [originalCoverPhysicalLength,
      ForwardElliptic.originalCoverReducedB] <;> ring

theorem originalCoverPhysicalPeriodCoordinatePi_continuous
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Continuous (originalCoverPhysicalPeriodCoordinatePi c a b) := by
  unfold originalCoverPhysicalPeriodCoordinatePi
  exact continuous_const.mul
    (flatPeriodCoordinatePiHomeomorph
      (ForwardElliptic.originalCoverReducedA c a)
      (ForwardElliptic.originalCoverReducedB c b)
      (ForwardElliptic.originalCoverReducedB_pos c b hb).ne').continuous

/-- Physical period plane measure, built FROM ACTUAL Euclidean
Lebesgue measure on the unit-coordinate fundamental cell. -/
def originalCoverPhysicalNormalizedPeriodMeasure
    (c : SpinDoubleCoverKind) (a b : ℝ) : Measure ℂ :=
  Measure.map (originalCoverPhysicalPeriodCoordinatePi c a b)
    ((volume : Measure (Fin 2 → ℝ)).restrict flatUnitCell)

local instance originalCoverPhysicalQuotientMeasurable
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    MeasurableSpace (ℂ ⧸ originalCoverPhysicalPeriodLattice c a b hb) :=
  borel _

local instance originalCoverPhysicalQuotientBorel
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    BorelSpace (ℂ ⧸ originalCoverPhysicalPeriodLattice c a b hb) :=
  ⟨rfl⟩

/-- The original physical quotient carries normalized actual
Euclidean period-cell area, not an arbitrary target measure. -/
def originalCoverPhysicalQuotientArea
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Measure (ℂ ⧸ originalCoverPhysicalPeriodLattice c a b hb) :=
  Measure.map
    (QuotientAddGroup.mk :
      ℂ → ℂ ⧸ originalCoverPhysicalPeriodLattice c a b hb)
    (originalCoverPhysicalNormalizedPeriodMeasure c a b)

/-- The literal physical period map followed by the original
cover coordinate homomorphism is the independently constructed
unit-cell torus projection, including both original periods. -/
theorem originalCoverPhysicalCoordinates_period_map
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (v : Fin 2 → ℝ) :
    originalCoverPhysicalCoordinatesHom c a b hb
      (originalCoverPhysicalPeriodCoordinatePi c a b v) =
        flatUnitProjection v := by
  let A := ForwardElliptic.originalCoverReducedA c a
  let B := ForwardElliptic.originalCoverReducedB c b
  let hB := (ForwardElliptic.originalCoverReducedB_pos c b hb).ne'
  let L := originalCoverPhysicalLength c
  have hL : (L:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (originalCoverPhysicalLength_pos c).ne'
  change flatComplexCoordinatesHom A B hB
    (((L:ℂ)*flatPeriodCoordinatePi A B v)/(L:ℂ)) =
      flatUnitProjection v
  rw [mul_div_cancel_left₀ _ hL]
  exact flatComplexCoordinates_period_map A B hB v

/-- The ACTUAL original Euclidean covering period-cell area maps
to the probability Haar measure on the true Fourier torus.
This is not installed as a measure-preservation hypothesis. -/
theorem originalCoverPhysicalCoordinates_map_normalized_area
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Measure.map (originalCoverPhysicalCoordinatesHom c a b hb)
      (originalCoverPhysicalNormalizedPeriodMeasure c a b) =
        (volume : Measure (UnitAddTorus (Fin 2))) := by
  unfold originalCoverPhysicalNormalizedPeriodMeasure
  rw [Measure.map_map
    (originalCoverPhysicalCoordinatesHom_continuous c a b hb).measurable
    (originalCoverPhysicalPeriodCoordinatePi_continuous c a b hb).measurable]
  have heq :
      originalCoverPhysicalCoordinatesHom c a b hb ∘
        originalCoverPhysicalPeriodCoordinatePi c a b =
          flatUnitProjection :=
    funext (originalCoverPhysicalCoordinates_period_map c a b hb)
  rw [heq,flatUnitProjection_map_cell]

/-- Physical complex quotient carries the proven Haar measure
under the original covering coordinate homeomorphism. -/
theorem originalCoverPhysicalQuotientHomeomorph_map_area
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Measure.map (originalCoverPhysicalQuotientHomeomorph c a b hb)
      (originalCoverPhysicalQuotientArea c a b hb) =
      (volume : Measure (UnitAddTorus (Fin 2))) := by
  unfold originalCoverPhysicalQuotientArea
  rw [Measure.map_map
    (originalCoverPhysicalQuotientHomeomorph c a b hb).continuous.measurable
    QuotientAddGroup.continuous_mk.measurable]
  exact originalCoverPhysicalCoordinates_map_normalized_area c a b hb

abbrev OriginalCoverPhysicalL2
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :=
  Lp ℂ 2 (originalCoverPhysicalQuotientArea c a b hb)

theorem originalCoverPhysicalQuotient_measurePreserving
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    MeasurePreserving
      (originalCoverPhysicalQuotientHomeomorph c a b hb)
      (originalCoverPhysicalQuotientArea c a b hb)
      (volume : Measure (UnitAddTorus (Fin 2))) :=
  ⟨(originalCoverPhysicalQuotientHomeomorph c a b hb).continuous.measurable,
    originalCoverPhysicalQuotientHomeomorph_map_area c a b hb⟩

/-- Original PHYSICAL complex-cover L² is unitarily identified
with the Fourier torus from its ACTUAL Euclidean period-cell
measure, not from a Fourier determinant formula. -/
def originalCoverPhysicalL2Equiv
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    FlatTorusL2 ≃ₗᵢ[ℂ] OriginalCoverPhysicalL2 c a b hb :=
  measureEquivL2
    (originalCoverPhysicalQuotientHomeomorph c a b hb).toMeasurableEquiv
    (originalCoverPhysicalQuotient_measurePreserving c a b hb)

/-- Geometric original reduced/physical quotient L² correspondence,
unitary because BOTH sides are constructed from their actual
normalized Euclidean covering period cells. -/
def originalCoverReducedToPhysicalL2Equiv
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    FlatComplexQuotientL2
      (ForwardElliptic.originalCoverReducedA c a)
      (ForwardElliptic.originalCoverReducedB c b)
      (ForwardElliptic.originalCoverReducedB_pos c b hb).ne' ≃ₗᵢ[ℂ]
        OriginalCoverPhysicalL2 c a b hb :=
  ((flatComplexQuotientL2Equiv
      (ForwardElliptic.originalCoverReducedA c a)
      (ForwardElliptic.originalCoverReducedB c b)
      (ForwardElliptic.originalCoverReducedB_pos c b hb).ne').symm).trans
    (originalCoverPhysicalL2Equiv c a b hb)

/-- The physical original-cover deck HOMEOMORPHISM is the
original complex quotient conjugate of the literal coordinate
half-period translation, not a diagonal operator definition. -/
def originalCoverPhysicalDeckHomeomorph
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    (ℂ ⧸ originalCoverPhysicalPeriodLattice c a b hb) ≃ₜ
      (ℂ ⧸ originalCoverPhysicalPeriodLattice c a b hb) :=
  ((originalCoverPhysicalQuotientHomeomorph c a b hb).trans
    (Homeomorph.addLeft (originalCoverDeckHalfTurn c))).trans
      (originalCoverPhysicalQuotientHomeomorph c a b hb).symm

/-- At EVERY point of the original complex-plane cover, the
geometric deck map is literally the translation by the original
period 1 (x/diagonal) or tau (y), modulo the physical cover lattice. -/
theorem originalCoverPhysicalDeckHomeomorph_mk
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (z : ℂ) :
    originalCoverPhysicalDeckHomeomorph c a b hb
      (QuotientAddGroup.mk z) =
    QuotientAddGroup.mk
      (z+originalCoverPhysicalDeckDisplacement c a b) := by
  let e := originalCoverPhysicalQuotientHomeomorph c a b hb
  apply e.injective
  have hdeck := originalCoverPhysicalDeckCoordinate_eq_halfTurn c a b hb
  change e (e.symm (originalCoverDeckHalfTurn c + e (QuotientAddGroup.mk z))) =
    e (QuotientAddGroup.mk (z+originalCoverPhysicalDeckDisplacement c a b))
  rw [e.apply_symm_apply]
  change originalCoverDeckHalfTurn c +
      originalCoverPhysicalCoordinatesHom c a b hb z =
    originalCoverPhysicalCoordinatesHom c a b hb
      (z+originalCoverPhysicalDeckDisplacement c a b)
  rw [map_add,hdeck]
  abel

/-- The original physical deck homeomorphism is involutive on
the ACTUAL Euclidean-cover quotient. -/
theorem originalCoverPhysicalDeckHomeomorph_involutive
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (z : ℂ ⧸ originalCoverPhysicalPeriodLattice c a b hb) :
    originalCoverPhysicalDeckHomeomorph c a b hb
      (originalCoverPhysicalDeckHomeomorph c a b hb z) = z := by
  let e := originalCoverPhysicalQuotientHomeomorph c a b hb
  apply e.injective
  change e (e.symm (originalCoverDeckHalfTurn c +
      e (e.symm (originalCoverDeckHalfTurn c + e z)))) = e z
  rw [e.apply_symm_apply, e.apply_symm_apply,
    ← add_assoc, originalCoverDeckHalfTurn_add_self, zero_add]

/-- THE ORIGINAL PHYSICAL COVER deck unitary on its genuine
Euclidean-period quotient L² measure. The map is constructed from
the actual normalized-cell measure-preserving quotient and Haar
translation, and is therefore a true geometric L² unitary. -/
def originalCoverPhysicalDeckL2Equiv
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    OriginalCoverPhysicalL2 c a b hb ≃ₗᵢ[ℂ]
      OriginalCoverPhysicalL2 c a b hb :=
  (((originalCoverPhysicalL2Equiv c a b hb).symm).trans
    (originalCoverDeckTorusL2Equiv c)).trans
      (originalCoverPhysicalL2Equiv c a b hb)

/-- Its Hilbert norm is preserved by the ACTUAL physical-cover
deck translation; no independent unitarity hypothesis is needed. -/
theorem originalCoverPhysicalDeckL2_norm
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : OriginalCoverPhysicalL2 c a b hb) :
    ‖originalCoverPhysicalDeckL2Equiv c a b hb f‖=‖f‖ :=
  (originalCoverPhysicalDeckL2Equiv c a b hb).norm_map f

end ArithCoh.Jorgenson.ForwardFlatTorus
