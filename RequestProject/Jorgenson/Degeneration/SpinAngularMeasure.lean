module

public import RequestProject.Jorgenson.Degeneration.SpinAngularSections
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # The actual angular fundamental interval and its circle measure

The spin coefficient is measured on one full turn, (0,1]. The genuine
quotient-circle measurable equivalence preserves this Lebesgue measure.
For period one, the ordinary circle volume is exactly normalized Haar.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set
open scoped Topology

namespace ArithCoh.Jorgenson.Degeneration.Spin

local instance angularPeriodPositive : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

abbrev AngularInterval := Ioc (0 : ℝ) (0 + 1)

def angularMeasure : Measure AngularInterval := Measure.comap Subtype.val volume

abbrev CircleAngularL2 := Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ)))
abbrev IntervalAngularL2 := Lp ℂ 2 angularMeasure

def circleIntervalEquiv : AddCircle (1 : ℝ) ≃ᵐ AngularInterval :=
  AddCircle.measurableEquivIoc 1 0

theorem circle_volume_eq_haar : (volume : Measure (AddCircle (1 : ℝ))) =
    AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  norm_num

theorem circleInterval_measurePreserving : MeasurePreserving circleIntervalEquiv
    (AddCircle.haarAddCircle (T := (1 : ℝ))) angularMeasure := by
  rw [← circle_volume_eq_haar]
  exact AddCircle.measurePreserving_equivIoc 1

theorem intervalCircle_measurePreserving : MeasurePreserving circleIntervalEquiv.symm
    angularMeasure (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
  MeasurePreserving.symm circleIntervalEquiv circleInterval_measurePreserving

/-- Pullback from the quotient to an actual angular fundamental interval. -/
def circleToInterval : CircleAngularL2 →ₗᵢ[ℂ] IntervalAngularL2 :=
  Lp.compMeasurePreservingₗᵢ (𝕜 := ℂ) circleIntervalEquiv.symm intervalCircle_measurePreserving

/-- Inverse pullback through the genuine measurable representative map. -/
def intervalToCircle : IntervalAngularL2 →ₗᵢ[ℂ] CircleAngularL2 :=
  Lp.compMeasurePreservingₗᵢ (𝕜 := ℂ) circleIntervalEquiv circleInterval_measurePreserving

theorem intervalToCircle_circleToInterval (f : CircleAngularL2) :
    intervalToCircle (circleToInterval f) = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (circleToInterval f) circleInterval_measurePreserving,
    circleInterval_measurePreserving.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving f intervalCircle_measurePreserving)] with q h1 h2
  exact h1.trans (by simpa only [Function.comp_apply, MeasurableEquiv.symm_apply_apply] using h2)

theorem circleToInterval_intervalToCircle (f : IntervalAngularL2) :
    circleToInterval (intervalToCircle f) = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (intervalToCircle f) intervalCircle_measurePreserving,
    intervalCircle_measurePreserving.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving f circleInterval_measurePreserving)] with q h1 h2
  exact h1.trans (by simpa only [Function.comp_apply, MeasurableEquiv.apply_symm_apply] using h2)

/-- The actual circle and fundamental-interval L² spaces are unitarily equivalent. -/
def circleIntervalUnitary : CircleAngularL2 ≃ₗᵢ[ℂ] IntervalAngularL2 where
  toFun := circleToInterval
  invFun := intervalToCircle
  left_inv := intervalToCircle_circleToInterval
  right_inv := circleToInterval_intervalToCircle
  map_add' := circleToInterval.map_add
  map_smul' := circleToInterval.map_smul
  norm_map' := circleToInterval.norm_map

end ArithCoh.Jorgenson.Degeneration.Spin
