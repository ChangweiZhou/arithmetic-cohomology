module

public import RequestProject.Archimedean.ComplexFibreSmoothRealCircleTraceCore
public import RequestProject.Archimedean.WentworthCircleRealSubspaceCore
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

set_option autoImplicit false

/-!
# Genuine real-valued closed subspace of Wentworth's complex circle L²

The old Fourier span result concerned COMPLEX linear combinations of
real traces. That does not prove density in real-valued L².

Use the original real-part continuous real-linear map
ℂ →L[ℝ] ℂ and its established Mathlib Lp composition to produce
an actual bounded real-linear projection P on the genuine Haar
circle H=L²(S¹,dθ/(2π);ℂ). Its closed fixed-point subspace is
exactly the correct REAL boundary Hilbert space.

This is the precise recipient for real harmonic trace density.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCircle

open MeasureTheory
open ArithCoh.Archimedean
open AlgebraicGeometry ArithCoh.Curves WentworthCollar

/-- Actual real-part projection of the existing COMPLEX Haar L²
space, using Mathlib's bounded real-linear Lp functor. This is not
a newly postulated boundary-realization operator. -/
def realProjection : H →L[ℝ] H :=
  scalarRealProjection.compLpL 2 AddCircle.haarAddCircle

/-- The incoming projection is literally the previously checked pointwise Haar map. -/
theorem realProjection_eq_realPartH : realProjection = realPartH := rfl

/-- The REAL circle Hilbert subspace, taken as the kernel of Id-P
in the ORIGINAL complex Haar H regarded as a real Hilbert space. -/
def RealH : Submodule ℝ H :=
  ((ContinuousLinearMap.id ℝ H) - realProjection).ker

theorem mem_RealH_iff (h : H) :
    h ∈ RealH ↔ realProjection h = h := by
  change h - realProjection h = 0 ↔ realProjection h = h
  exact sub_eq_zero.trans eq_comm

/-- Equality of the original fixed-point carrier with the accepted real Haar range. -/
theorem RealH_eq_realBoundarySubspace : RealH = realBoundarySubspace := by
  ext h
  rw [mem_RealH_iff, mem_realBoundarySubspace_iff, realProjection_eq_realPartH]

/-- This subspace is closed because P is the ACTUAL bounded L²
projection. No completion of a separate real mode model is used. -/
theorem isClosed_RealH : IsClosed (RealH : Set H) :=
  ((ContinuousLinearMap.id ℝ H) - realProjection).isClosed_ker

/-- Pointwise real projection is literally idempotent, hence the
original Haar-L² real projection is an idempotent bounded map. -/
theorem realProjection_idempotent (h : H) :
    realProjection (realProjection h) = realProjection h  := by
  simpa only [realProjection_eq_realPartH] using realPartH_idempotent h

/-- Every projected original complex Haar function is in the real
fixed-point subspace. -/
theorem realProjection_mem_RealH (h : H) :
    realProjection h ∈ RealH :=
  (mem_RealH_iff _).mpr (realProjection_idempotent h)

/-- The original real-valued periodic smooth circle function is FIXED
by the constructed real Haar projection, including constants. -/
theorem realProjection_periodicTrace
    (f : ℝ → ℝ) (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) :
    realProjection (periodicTrace f hf hp) = periodicTrace f hf hp  := by
  simpa only [realProjection_eq_realPartH] using realPartH_periodicTrace f hf hp

local instance originalRealHaarTraceTopology
    {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- Every real Haar circle trace of an ORIGINAL global smooth scalar
belongs to the actual closed real Hilbert subspace. -/
theorem originalSmoothRealTrace_mem_RealH
    {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (j : ComplexFibreLineFrameChartIndex C σ
      (SheafOfModules.unit C.X.ringCatSheaf))
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) j).target)
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreSmoothScalarRealCircleTraceAt
      C σ hSmooth j b hBj f ∈ RealH := by
  let u := complexFibreScalarRealDiskField C σ hSmooth
    (complexFibreSmoothScalarRealPart C σ hSmooth f) j b hBj
  let hu := complexFibreScalarRealDiskField_smooth C σ hSmooth
    (complexFibreSmoothScalarRealPart C σ hSmooth f) j b hBj
  apply (mem_RealH_iff _).mpr
  change realProjection
      (roundDiskTrace u hu b) = roundDiskTrace u hu b
  unfold roundDiskTrace boundaryTrace
  exact realProjection_periodicTrace
    (fun θ => logPullback u (b, θ))
    ((contDiff_logPullback hu).continuous.comp
      (continuous_const.prodMk continuous_id))
    (logPullback_periodic u b)

end ArithCoh.Archimedean.WentworthCircle
end
