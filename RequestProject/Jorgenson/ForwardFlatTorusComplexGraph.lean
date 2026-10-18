module

public import RequestProject.Jorgenson.ForwardFlatTorusComplexL2Continuous
public import RequestProject.Jorgenson.ForwardFlatTorusComplexC2Inverse
public import RequestProject.Jorgenson.ForwardFlatTorusSmoothClosure

/-! The graph formed by actual original-cover C2 functions and their literal
period-metric Laplacians has exactly the unitary-transferred closed graph. -/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance flatComplexGraphCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance flatComplexGraphCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance flatComplexGraphQuotientMeasurable (a b : ℝ) (hb : b ≠ 0) :
    MeasurableSpace (ℂ ⧸ flatComplexPeriodLattice a b hb) := borel _
local instance flatComplexGraphQuotientBorel (a b : ℝ) (hb : b ≠ 0) :
    BorelSpace (ℂ ⧸ flatComplexPeriodLattice a b hb) := ⟨rfl⟩
local instance flatComplexGraphCompact (a b : ℝ) (hb : b ≠ 0) :
    CompactSpace (ℂ ⧸ flatComplexPeriodLattice a b hb) := flatComplexQuotient_compact a b hb
local instance flatComplexGraphProbability (a b : ℝ) (hb : b ≠ 0) :
    IsProbabilityMeasure (flatComplexQuotientArea a b hb) := flatComplexQuotientArea_probability a b hb

/-- Both graph components are transported by the proved geometric unitary. -/
def flatComplexL2PairHomeomorph (a b : ℝ) (hb : b ≠ 0) :
    (FlatTorusL2 × FlatTorusL2) ≃ₜ
      (FlatComplexQuotientL2 a b hb × FlatComplexQuotientL2 a b hb) :=
  (flatComplexQuotientL2Equiv a b hb).toHomeomorph.prodCongr
    (flatComplexQuotientL2Equiv a b hb).toHomeomorph

/-- This graph uses actual continuous functions on the original complex quotient,
ordinary derivatives on its actual covering plane, and actual Euclidean quotient area. -/
def flatComplexC2Graph (a b : ℝ) (hb : b ≠ 0) :
    Set (FlatComplexQuotientL2 a b hb × FlatComplexQuotientL2 a b hb) :=
  Set.range (fun q : Σ f : C(ℂ ⧸ flatComplexPeriodLattice a b hb, ℂ),
      FlatComplexC2Derivatives a b hb f =>
    (ContinuousMap.toLp 2 (flatComplexQuotientArea a b hb) ℂ q.1,
      ContinuousMap.toLp 2 (flatComplexQuotientArea a b hb) ℂ (flatComplexC2Laplacian q.2)))

/-- Equality is proved in both directions by constructing the actual derivative data. -/
theorem flatComplexC2Graph_eq_image (a b : ℝ) (hb : b ≠ 0) :
    flatComplexC2Graph a b hb =
      flatComplexL2PairHomeomorph a b hb '' flatTorusC2Graph a b := by
  ext p
  constructor
  · rintro ⟨⟨f, D⟩, rfl⟩
    refine ⟨(ContinuousMap.toLp 2 volume ℂ (flatComplexContinuousToTorus a b hb f),
      ContinuousMap.toLp 2 volume ℂ (flatTorusC2Laplacian a b D.toTorus)),
      ⟨⟨flatComplexContinuousToTorus a b hb f, D.toTorus⟩, rfl⟩, ?_⟩
    apply Prod.ext
    · exact flatComplexQuotientL2Equiv_continuous a b hb f
    · change flatComplexQuotientL2Equiv a b hb
        (ContinuousMap.toLp 2 volume ℂ (flatTorusC2Laplacian a b D.toTorus)) =
          ContinuousMap.toLp 2 (flatComplexQuotientArea a b hb) ℂ (flatComplexC2Laplacian D)
      rw [← flatComplexC2Laplacian_toTorus D]
      exact flatComplexQuotientL2Equiv_continuous a b hb (flatComplexC2Laplacian D)
  · rintro ⟨p, ⟨⟨f, D⟩, rfl⟩, rfl⟩
    refine ⟨⟨flatTorusContinuousToComplex a b hb f, D.toComplex a b hb⟩, ?_⟩
    apply Prod.ext
    · have h := flatComplexQuotientL2Equiv_continuous a b hb (flatTorusContinuousToComplex a b hb f)
      rw [flatComplexContinuousToTorus_inverse] at h
      exact h.symm
    · change ContinuousMap.toLp 2 (flatComplexQuotientArea a b hb) ℂ
        (flatComplexC2Laplacian (D.toComplex a b hb)) =
          flatComplexQuotientL2Equiv a b hb (ContinuousMap.toLp 2 volume ℂ (flatTorusC2Laplacian a b D))
      rw [flatComplexC2Laplacian_of_torus]
      have h := flatComplexQuotientL2Equiv_continuous a b hb
        (flatTorusContinuousToComplex a b hb (flatTorusC2Laplacian a b D))
      rw [flatComplexContinuousToTorus_inverse] at h
      exact h.symm

/-- The actual original-complex differential graph closure is identified without
assuming a spectral or geometric operator correspondence. -/
theorem flatComplexC2Graph_closure (a b : ℝ) (hb : b ≠ 0) :
    closure (flatComplexC2Graph a b hb) =
      flatComplexL2PairHomeomorph a b hb ''
        ((flatTorusClosedLaplacian a b).graph : Set (FlatTorusL2 × FlatTorusL2)) := by
  rw [flatComplexC2Graph_eq_image,
    ← (flatComplexL2PairHomeomorph a b hb).image_closure, flatTorusC2Graph_closure]

end ArithCoh.Jorgenson.ForwardFlatTorus
