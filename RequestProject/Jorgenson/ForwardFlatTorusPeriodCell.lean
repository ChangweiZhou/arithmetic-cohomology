module

public import RequestProject.Jorgenson.ForwardFlatTorusAreaCoordinates
public import RequestProject.Jorgenson.ForwardFlatTorusCellMeasure
public import RequestProject.Jorgenson.ForwardFlatTorusComplexHomeomorph

/-! The normalized actual Euclidean period-cell measure projects to the
probability-Haar measure of the Fourier torus under the original coordinate map. -/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance flatPeriodCellCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance flatPeriodCellCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def flatPeriodCoordinatePiHomeomorph (a b : ℝ) (hb : b ≠ 0) :
    (Fin 2 → ℝ) ≃ₜ ℂ :=
  (Homeomorph.finTwoArrow (X := ℝ)).trans (flatPeriodCoordinateEquiv a b hb).toHomeomorph

def flatComplexPeriodCell (a b : ℝ) : Set ℂ :=
  flatPeriodCoordinatePi a b '' flatUnitCell

/-- The normalized restriction of actual Euclidean area to the period cell. -/
def flatNormalizedPeriodCellMeasure (a b : ℝ) : Measure ℂ :=
  ENNReal.ofReal |b⁻¹| • (volume : Measure ℂ).restrict (flatComplexPeriodCell a b)

/-- This actual area measure is exactly the transported Euclidean unit-cell measure. -/
theorem flatNormalizedPeriodCellMeasure_eq (a b : ℝ) (hb : b ≠ 0) :
    Measure.map (flatPeriodCoordinatePi a b)
      ((volume : Measure (Fin 2 → ℝ)).restrict flatUnitCell) =
      flatNormalizedPeriodCellMeasure a b := by
  let e := flatPeriodCoordinatePiHomeomorph a b hb
  have h := congrArg (fun μ : Measure ℂ => μ.restrict (e '' flatUnitCell))
    (flatPeriodCoordinatePi_map_volume a b hb)
  change (Measure.map e volume).restrict (e '' flatUnitCell) =
    (ENNReal.ofReal |b⁻¹| • (volume : Measure ℂ)).restrict (e '' flatUnitCell) at h
  have hr : (Measure.map e (volume : Measure (Fin 2 → ℝ))).restrict (e '' flatUnitCell) =
      Measure.map e (volume.restrict (e ⁻¹' (e '' flatUnitCell))) := by
    simpa only [Homeomorph.toMeasurableEquiv_coe] using
      (e.toMeasurableEquiv.restrict_map (volume : Measure (Fin 2 → ℝ)) (e '' flatUnitCell))
  rw [hr, Set.preimage_image_eq _ e.injective, Measure.restrict_smul] at h
  exact h

theorem flatComplexCoordinates_period_map (a b : ℝ) (hb : b ≠ 0) (x : Fin 2 → ℝ) :
    flatComplexCoordinatesHom a b hb (flatPeriodCoordinatePi a b x) = flatUnitProjection x := by
  let e := flatPeriodCoordinateEquiv a b hb
  change ![((e.symm (e (x 0, x 1))).1 : UnitAddCircle),
    ((e.symm (e (x 0, x 1))).2 : UnitAddCircle)] = _
  rw [e.symm_apply_apply]
  funext i
  fin_cases i <;> rfl

/-- The original inverse-period quotient coordinates preserve normalized geometric area. -/
theorem flatComplexCoordinates_map_normalized_area (a b : ℝ) (hb : b ≠ 0) :
    Measure.map (flatComplexCoordinatesHom a b hb) (flatNormalizedPeriodCellMeasure a b) =
      (volume : Measure (UnitAddTorus (Fin 2))) := by
  have hm : Measurable (flatPeriodCoordinatePi a b) :=
    (flatPeriodCoordinatePiHomeomorph a b hb).continuous.measurable
  rw [← flatNormalizedPeriodCellMeasure_eq a b hb,
    Measure.map_map (flatComplexCoordinatesHom_continuous a b hb).measurable hm]
  have h : flatComplexCoordinatesHom a b hb ∘ flatPeriodCoordinatePi a b =
      flatUnitProjection := funext (flatComplexCoordinates_period_map a b hb)
  rw [h, flatUnitProjection_map_cell]

local instance flatPeriodQuotientMeasurable (a b : ℝ) (hb : b ≠ 0) :
    MeasurableSpace (ℂ ⧸ flatComplexPeriodLattice a b hb) := borel _
local instance flatPeriodQuotientBorel (a b : ℝ) (hb : b ≠ 0) :
    BorelSpace (ℂ ⧸ flatComplexPeriodLattice a b hb) := ⟨rfl⟩

/-- Actual normalized quotient area, projected from the Euclidean period cell. -/
def flatComplexQuotientArea (a b : ℝ) (hb : b ≠ 0) :
    Measure (ℂ ⧸ flatComplexPeriodLattice a b hb) :=
  Measure.map (QuotientAddGroup.mk : ℂ → ℂ ⧸ flatComplexPeriodLattice a b hb)
    (flatNormalizedPeriodCellMeasure a b)

/-- The constructed complex-period homeomorphism transports actual normalized area to Haar. -/
theorem flatComplexQuotientHomeomorph_map_area (a b : ℝ) (hb : b ≠ 0) :
    Measure.map (flatComplexQuotientHomeomorph a b hb) (flatComplexQuotientArea a b hb) =
      (volume : Measure (UnitAddTorus (Fin 2))) := by
  unfold flatComplexQuotientArea
  rw [Measure.map_map (flatComplexQuotientHomeomorph a b hb).continuous.measurable
    QuotientAddGroup.continuous_mk.measurable]
  exact flatComplexCoordinates_map_normalized_area a b hb

end ArithCoh.Jorgenson.ForwardFlatTorus
