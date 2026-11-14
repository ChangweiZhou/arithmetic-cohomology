module

public import RequestProject.Jorgenson.ForwardFlatTorusComplexL2
public import RequestProject.Jorgenson.ForwardFlatTorusComplexC2

/-! Literal continuous-function representatives under the actual geometric L2 unitary. -/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance flatComplexContinuousCircleMeasure : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩
local instance flatComplexContinuousCircleProbability :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance flatComplexContinuousQuotientMeasurable (a b : ℝ) (hb : b ≠ 0) :
    MeasurableSpace (ℂ ⧸ flatComplexPeriodLattice a b hb) := borel _
local instance flatComplexContinuousQuotientBorel (a b : ℝ) (hb : b ≠ 0) :
    BorelSpace (ℂ ⧸ flatComplexPeriodLattice a b hb) := ⟨rfl⟩

/-- Compactness is produced by the actual quotient coordinate homeomorphism. -/
theorem flatComplexQuotient_compact (a b : ℝ) (hb : b ≠ 0) :
    CompactSpace (ℂ ⧸ flatComplexPeriodLattice a b hb) :=
  (flatComplexQuotientHomeomorph a b hb).symm.compactSpace

/-- The actual normalized Euclidean quotient area has total mass one. -/
theorem flatComplexQuotientArea_probability (a b : ℝ) (hb : b ≠ 0) :
    IsProbabilityMeasure (flatComplexQuotientArea a b hb) := by
  haveI : IsProbabilityMeasure
      (Measure.map (flatComplexQuotientHomeomorph a b hb) (flatComplexQuotientArea a b hb)) := by
    rw [flatComplexQuotientHomeomorph_map_area]
    infer_instance
  exact Measure.isProbabilityMeasure_of_map (flatComplexQuotientHomeomorph a b hb)

local instance flatComplexContinuousCompact (a b : ℝ) (hb : b ≠ 0) :
    CompactSpace (ℂ ⧸ flatComplexPeriodLattice a b hb) := flatComplexQuotient_compact a b hb
local instance flatComplexContinuousProbability (a b : ℝ) (hb : b ≠ 0) :
    IsProbabilityMeasure (flatComplexQuotientArea a b hb) := flatComplexQuotientArea_probability a b hb

/-- The unitary sends an actual continuous coordinate representative to the same
original continuous function, with its genuine geometric-area L2 class. -/
theorem flatComplexQuotientL2Equiv_continuous (a b : ℝ) (hb : b ≠ 0)
    (f : C(ℂ ⧸ flatComplexPeriodLattice a b hb, ℂ)) :
    flatComplexQuotientL2Equiv a b hb
      (ContinuousMap.toLp 2 volume ℂ (flatComplexContinuousToTorus a b hb f)) =
      ContinuousMap.toLp 2 (flatComplexQuotientArea a b hb) ℂ f := by
  apply Lp.ext
  have h0 := flatComplexQuotientL2Equiv_coeFn a b hb
    (ContinuousMap.toLp 2 volume ℂ (flatComplexContinuousToTorus a b hb f))
  have h1 := (flatComplexQuotientHomeomorph_measurePreserving a b hb).quasiMeasurePreserving.ae
    (ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ)
      (flatComplexContinuousToTorus a b hb f))
  have h2 := ContinuousMap.coeFn_toLp (p := 2)
    (μ := flatComplexQuotientArea a b hb) (𝕜 := ℂ) f
  filter_upwards [h0, h1, h2] with z hz hz1 hz2
  calc
    _ = (ContinuousMap.toLp 2 volume ℂ (flatComplexContinuousToTorus a b hb f))
        (flatComplexQuotientHomeomorph a b hb z) := hz
    _ = flatComplexContinuousToTorus a b hb f (flatComplexQuotientHomeomorph a b hb z) := hz1
    _ = f z := by
      change f ((flatComplexQuotientHomeomorph a b hb).symm
        (flatComplexQuotientHomeomorph a b hb z)) = f z
      rw [Homeomorph.symm_apply_apply]
    _ = (ContinuousMap.toLp 2 (flatComplexQuotientArea a b hb) ℂ f) z := hz2.symm

end ArithCoh.Jorgenson.ForwardFlatTorus
