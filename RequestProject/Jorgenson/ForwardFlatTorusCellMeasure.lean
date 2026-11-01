module

public import Mathlib.Analysis.Fourier.AddCircleMulti

/-! The actual unit coordinate cell projects to probability Haar measure
on the Fourier torus. -/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance flatCellMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance flatCellProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def flatUnitCell : Set (Fin 2 → ℝ) :=
  Set.univ.pi (fun _ => Set.Ioc (0 : ℝ) 1)

def flatUnitProjection (x : Fin 2 → ℝ) : UnitAddTorus (Fin 2) :=
  fun i => (x i : UnitAddCircle)

/-- Actual quotient coordinates send the Euclidean cell to probability Haar. -/
theorem flatUnitProjection_measurePreserving :
    MeasurePreserving flatUnitProjection
      ((volume : Measure (Fin 2 → ℝ)).restrict flatUnitCell)
      (volume : Measure (UnitAddTorus (Fin 2))) := by
  have hc : MeasurePreserving (fun x : ℝ => (x : UnitAddCircle))
      ((volume : Measure ℝ).restrict (Set.Ioc 0 1)) AddCircle.haarAddCircle := by
    simpa only [zero_add, AddCircle.volume_eq_smul_haarAddCircle,
      ENNReal.ofReal_one, one_smul] using UnitAddCircle.measurePreserving_mk 0
  have h := measurePreserving_pi
    (fun _ : Fin 2 => (volume : Measure ℝ).restrict (Set.Ioc 0 1))
    (fun _ : Fin 2 => AddCircle.haarAddCircle) (fun _ => hc)
  change MeasurePreserving flatUnitProjection
    ((Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ))).restrict flatUnitCell)
    (Measure.pi (fun _ : Fin 2 => AddCircle.haarAddCircle))
  rw [flatUnitCell, Measure.restrict_pi_pi]
  exact h

/-- The coordinate-cell pushforward is the precise Fourier measure. -/
theorem flatUnitProjection_map_cell :
    Measure.map flatUnitProjection
      ((volume : Measure (Fin 2 → ℝ)).restrict flatUnitCell) =
      (volume : Measure (UnitAddTorus (Fin 2))) :=
  flatUnitProjection_measurePreserving.map_eq

end ArithCoh.Jorgenson.ForwardFlatTorus
