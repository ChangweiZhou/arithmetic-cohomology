module

public import RequestProject.Jorgenson.ForwardFlatTorusPeriodCell
public import RequestProject.Jorgenson.ForwardFlatTorusClosedLaplacian
public import RequestProject.Jorgenson.ForwardLpMeasureEquiv

/-! Actual L2 unitary identification for the original complex-period quotient
with normalized Euclidean area, under its proved coordinate homeomorphism. -/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance flatComplexL2CircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance flatComplexL2QuotientMeasurable (a b : ℝ) (hb : b ≠ 0) :
    MeasurableSpace (ℂ ⧸ flatComplexPeriodLattice a b hb) := borel _
local instance flatComplexL2QuotientBorel (a b : ℝ) (hb : b ≠ 0) :
    BorelSpace (ℂ ⧸ flatComplexPeriodLattice a b hb) := ⟨rfl⟩

abbrev FlatComplexQuotientL2 (a b : ℝ) (hb : b ≠ 0) :=
  Lp ℂ 2 (flatComplexQuotientArea a b hb)

theorem flatComplexQuotientHomeomorph_measurePreserving (a b : ℝ) (hb : b ≠ 0) :
    MeasurePreserving (flatComplexQuotientHomeomorph a b hb)
      (flatComplexQuotientArea a b hb) (volume : Measure (UnitAddTorus (Fin 2))) :=
  ⟨(flatComplexQuotientHomeomorph a b hb).continuous.measurable,
    flatComplexQuotientHomeomorph_map_area a b hb⟩

/-- Actual pullback along the original period quotient map, now a proved unitary. -/
def flatComplexQuotientL2Equiv (a b : ℝ) (hb : b ≠ 0) :
    FlatTorusL2 ≃ₗᵢ[ℂ] FlatComplexQuotientL2 a b hb :=
  ArithCoh.Jorgenson.ForwardLpMeasureEquiv.measureEquivL2
    (flatComplexQuotientHomeomorph a b hb).toMeasurableEquiv
    (flatComplexQuotientHomeomorph_measurePreserving a b hb)

theorem flatComplexQuotientL2Equiv_coeFn (a b : ℝ) (hb : b ≠ 0) (f : FlatTorusL2) :
    flatComplexQuotientL2Equiv a b hb f =ᵐ[flatComplexQuotientArea a b hb]
      f ∘ flatComplexQuotientHomeomorph a b hb :=
  ArithCoh.Jorgenson.ForwardLpMeasureEquiv.measureEquivL2_coeFn _ _ f

theorem flatComplexQuotientL2Equiv_norm (a b : ℝ) (hb : b ≠ 0) (f : FlatTorusL2) :
    ‖flatComplexQuotientL2Equiv a b hb f‖ = ‖f‖ :=
  (flatComplexQuotientL2Equiv a b hb).norm_map f

end ArithCoh.Jorgenson.ForwardFlatTorus
