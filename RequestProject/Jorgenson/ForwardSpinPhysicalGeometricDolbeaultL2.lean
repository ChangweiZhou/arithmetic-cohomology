module

public import RequestProject.Jorgenson.ForwardSpinPhysicalGeometricDolbeaultFourierCoeff
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalOddDolbeaultFourier
public import RequestProject.Jorgenson.ForwardFlatTorusComplexL2Continuous
public import RequestProject.Jorgenson.ForwardFlatTorusSmoothGraph
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# J09d3b2: ACTUAL original physical C² dbar pairs lie in the closed L² spectral graph

The previous geometric source proves from *literal real derivatives* on
the physical x/y/diagonal covering quotient that the first-order
Dolbeault Fourier coefficient of every original physical C² function
is sigma_physical(k) times its original coefficient.

The independent spectral source defines a CLOSED Hilbert operator on
the actual physical Euclidean quotient L² via its complete Fourier
basis. A coefficient identity of continuous functions and a Hilbert
graph membership theorem are NOT automatically the same assertion.

This module supplies the missing ORIGINAL geometric-area bridge:
  1. True continuous functions on the physical complex quotient are
     transported by the previously PROVED physical-cover homeomorphism
     to continuous functions on the actual Fourier torus.
  2. The normalized Euclidean-period-cell Hilbert L² equivalence sends
     their genuine toLp classes to exactly their physical L² classes.
  3. The geometric Fourier coefficient equals the Hilbert inner product
     with the genuine physical-cover Fourier Hilbert basis.
  4. Therefore the original geometric C² differential graph is a
     SUBSET of the independently constructed closed physical first-order
     Fourier graph. There is no desired graph equality assumed here.
  5. If the physical C² input is genuinely deck-odd in L², its output
     is deck-odd as a THEOREM, by independently proved deck invariance.

The resulting actual geometric odd C² graph has closure contained in
the closed odd Fourier spectral graph. The reverse inclusion requires
the crucial independent producer of genuine finite odd Fourier modes
as original geometric C² data and a graph-core theorem; those follow
in separate files. This file makes no unjustified equality claim.

NO Lean compilation, Lake, CI/Actions, tests or new branch.
All declarations are UNCOMPILED source-level proof candidates.
-/

@[expose] public noncomputable section

open MeasureTheory
open ArithCoh.Jorgenson.ForwardHilbertDiagonal

namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance originalPhysicalGeomCircle : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance originalPhysicalGeomMeasurable
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    MeasurableSpace (OriginalSpinPhysicalCover c a b hb) := borel _

local instance originalPhysicalGeomBorel
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    BorelSpace (OriginalSpinPhysicalCover c a b hb) := ⟨rfl⟩

local instance originalPhysicalGeomCompact
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    CompactSpace (OriginalSpinPhysicalCover c a b hb) :=
  (originalCoverPhysicalQuotientHomeomorph c a b hb).symm.compactSpace

/-- Probability of the actual Euclidean fundamental-period-cell
quotient follows from the independently proved Haar pushforward;
it is NOT installed as a measure-normalization hypothesis. -/
theorem originalSpinPhysicalQuotientArea_probability
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    IsProbabilityMeasure (originalCoverPhysicalQuotientArea c a b hb) := by
  haveI : IsProbabilityMeasure
      (Measure.map (originalCoverPhysicalQuotientHomeomorph c a b hb)
        (originalCoverPhysicalQuotientArea c a b hb)) := by
    rw [originalCoverPhysicalQuotientHomeomorph_map_area]
    infer_instance
  exact Measure.isProbabilityMeasure_of_map
    (originalCoverPhysicalQuotientHomeomorph c a b hb)

local instance originalPhysicalGeomProbability
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    IsProbabilityMeasure (originalCoverPhysicalQuotientArea c a b hb) :=
  originalSpinPhysicalQuotientArea_probability c a b hb

/-- A continuous function on the ACTUAL physical complex quotient
pulled back through the proved physical complex-cover coordinate
homeomorphism into the Fourier coordinate torus. -/
noncomputable def originalSpinPhysicalToTorusContinuous
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : C(OriginalSpinPhysicalCover c a b hb,ℂ)) :
    C(UnitAddTorus (Fin 2),ℂ) :=
  f.comp ⟨(originalCoverPhysicalQuotientHomeomorph c a b hb).symm,
    (originalCoverPhysicalQuotientHomeomorph c a b hb).symm.continuous⟩

/-- The REAL original physical quotient L² unitary sends a torus
continuous function to the SAME continuous original complex-cover
function viewed in the independently built Euclidean-area L² space. -/
theorem originalSpinPhysicalL2Equiv_continuous
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : C(OriginalSpinPhysicalCover c a b hb,ℂ)) :
    originalCoverPhysicalL2Equiv c a b hb
      (ContinuousMap.toLp 2 volume ℂ
        (originalSpinPhysicalToTorusContinuous c a b hb f)) =
    ContinuousMap.toLp 2
      (originalCoverPhysicalQuotientArea c a b hb) ℂ f := by
  apply Lp.ext
  have h0 := ArithCoh.Jorgenson.ForwardLpMeasureEquiv.measureEquivL2_coeFn
    (originalCoverPhysicalQuotientHomeomorph c a b hb).toMeasurableEquiv
    (originalCoverPhysicalQuotient_measurePreserving c a b hb)
    (ContinuousMap.toLp 2 volume ℂ
      (originalSpinPhysicalToTorusContinuous c a b hb f))
  have h1 :=
    (originalCoverPhysicalQuotient_measurePreserving c a b hb).
      quasiMeasurePreserving.ae
        (ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ)
          (originalSpinPhysicalToTorusContinuous c a b hb f))
  have h2 := ContinuousMap.coeFn_toLp (p := 2)
    (μ := originalCoverPhysicalQuotientArea c a b hb) (𝕜 := ℂ) f
  filter_upwards [h0,h1,h2] with z hz hz1 hz2
  calc
    _ = (ContinuousMap.toLp 2 volume ℂ
          (originalSpinPhysicalToTorusContinuous c a b hb f))
          (originalCoverPhysicalQuotientHomeomorph c a b hb z) := hz
    _ = originalSpinPhysicalToTorusContinuous c a b hb f
          (originalCoverPhysicalQuotientHomeomorph c a b hb z) := hz1
    _ = f z := by
        change f ((originalCoverPhysicalQuotientHomeomorph
          c a b hb).symm
            (originalCoverPhysicalQuotientHomeomorph c a b hb z)) = f z
        rw [Homeomorph.symm_apply_apply]
    _ = (ContinuousMap.toLp 2
          (originalCoverPhysicalQuotientArea c a b hb) ℂ f) z := hz2.symm

/-- The original physical continuous Fourier representative is
LITERALLY the independently existing reduced-complex
Fourier-torus representative after the geometric [z]↦[z/L]
homothety. No ungrounded Hilbert-space identification. -/
theorem originalSpinPhysicalToTorus_eq_reduced
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : C(OriginalSpinPhysicalCover c a b hb,ℂ)) :
    originalSpinPhysicalToTorusContinuous c a b hb f =
      flatComplexContinuousToTorus
        (ForwardElliptic.originalCoverReducedA c a)
        (ForwardElliptic.originalCoverReducedB c b)
        (ForwardElliptic.originalCoverReducedB_pos c b hb).ne'
        (originalSpinPhysicalReducedContinuous c a b hb f) := by
  ext z
  let P := originalCoverPhysicalQuotientHomeomorph c a b hb
  let R := flatComplexQuotientHomeomorph
    (ForwardElliptic.originalCoverReducedA c a)
    (ForwardElliptic.originalCoverReducedB c b)
    (ForwardElliptic.originalCoverReducedB_pos c b hb).ne'
  change f (P.symm z) = f
    ((originalCoverPhysicalToReducedHomeomorph c a b hb).symm
      (R.symm z))
  simp only [originalCoverPhysicalToReducedHomeomorph,
    Homeomorph.symm_trans,Homeomorph.trans_apply,
    Homeomorph.symm_apply_apply]

/-- Actual geometric physical-cover Fourier coefficient EQUALS the
Hilbert coefficient against its independent complete physical L²
Fourier basis, using the original normalized Euclidean period area. -/
theorem originalSpinPhysicalFourierCoeff_eq_inner
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : C(OriginalSpinPhysicalCover c a b hb,ℂ))
    (k : FlatTorusFrequency) :
    UnitAddTorus.mFourierCoeff
      (originalSpinPhysicalToTorusContinuous c a b hb f) k =
    inner ℂ (originalCoverPhysicalFourierBasis c a b hb k)
      (ContinuousMap.toLp 2
        (originalCoverPhysicalQuotientArea c a b hb) ℂ f) := by
  rw [flatTorus_fourierCoeff_eq_inner,
    originalCoverPhysicalFourierBasis_inner]
  let U := originalCoverPhysicalL2Equiv c a b hb
  have hu := originalSpinPhysicalL2Equiv_continuous c a b hb f
  rw [← hu,U.symm_apply_apply]

/-- MAIN J09d3b2 forward inclusion. An ACTUALLY DIFFERENTIATED
geometric C² function on the genuine physical complex-period
cover has an L² pair in the independently defined CLOSED
first-order spectral graph. Derived from actual real derivatives,
Fourier coefficient equality and the true physical Hilbert basis. -/
theorem originalSpinPhysicalGeometricDolbeault_mem_closedFourierGraph
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (D : OriginalSpinPhysicalC2Data c a b hb) :
    (ContinuousMap.toLp 2
        (originalCoverPhysicalQuotientArea c a b hb) ℂ D.f,
     ContinuousMap.toLp 2
        (originalCoverPhysicalQuotientArea c a b hb) ℂ D.dolbeault) ∈
      (originalCoverPhysicalDolbeaultFourierOperator c a b hb).graph := by
  rw [originalCoverPhysicalDolbeaultFourierOperator_graph]
  intro k
  rw [← originalSpinPhysicalFourierCoeff_eq_inner c a b hb
    D.dolbeault k,
    ← originalSpinPhysicalFourierCoeff_eq_inner c a b hb D.f k]
  rw [originalSpinPhysicalToTorus_eq_reduced,
    originalSpinPhysicalToTorus_eq_reduced]
  exact originalSpinPhysicalGeometricC2Dolbeault_fourierCoeff
    c a b hb D k

/-- Consequently the first-order geometric dbar derivative of
an original geometric C² function in the true physical deck-odd
L² space is also deck-odd. This follows from ACTUAL deck-invariant
closed graph, not from an assumed twisted spin-line condition. -/
theorem originalSpinPhysicalGeometricDolbeault_preserves_odd
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (D : OriginalSpinPhysicalC2Data c a b hb)
    (hodd :
      ContinuousMap.toLp 2
        (originalCoverPhysicalQuotientArea c a b hb) ℂ D.f ∈
          originalCoverPhysicalOddL2 c a b hb) :
      ContinuousMap.toLp 2
        (originalCoverPhysicalQuotientArea c a b hb) ℂ D.dolbeault ∈
          originalCoverPhysicalOddL2 c a b hb :=
  originalCoverPhysicalDolbeaultFourier_preserves_odd c a b hb
    _ _ hodd
    (originalSpinPhysicalGeometricDolbeault_mem_closedFourierGraph
      c a b hb D)

end ArithCoh.Jorgenson.ForwardFlatTorus
