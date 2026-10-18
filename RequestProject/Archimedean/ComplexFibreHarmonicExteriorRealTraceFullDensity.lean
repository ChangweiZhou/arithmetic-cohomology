module

public import RequestProject.Archimedean.ComplexFibreHarmonicExteriorRealTraceDensity
public import RequestProject.Archimedean.WentworthCircleRealSubspace

set_option autoImplicit false

/-!
# EXACT real Haar-L² trace-density target for ACTUAL harmonic exteriors

The previous direction established that the entire REAL circle-Haar-L²
subspace is contained in the closure of original smooth harmonic exterior
traces. Conversely, each original smooth real trace is the literal
periodicTrace of a REAL-valued smooth Cartesian field. By the proved
pointwise real L² projection identity, its circle L² class belongs
to the CLOSED real-valued subspace.

Thus the closure of the genuine smooth harmonic exterior real trace set
is EXACTLY the entire real-valued Haar-L² boundary space. This is
stronger and more precise than the statement that the complex-linear
span of the traces is dense in the complex boundary Hilbert space.

The proof imports no abstract boundary-value solvability theorem and
does not identify a geometric Dirichlet-to-Neumann operator with
the universal annulus Fourier symbol. Those remain separate steps.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthCollar
open WentworthCircle

/-- Every actual C² Cartesian REAL field has its genuine geometric
round-circle Haar-L² trace in the closed REAL boundary subspace. -/
theorem roundDiskTrace_mem_realBoundarySubspace
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u) (b : ℝ) :
    roundDiskTrace u hu b ∈ realBoundarySubspace := by
  change periodicTrace (fun θ => logPullback u (b, θ))
    ((contDiff_logPullback hu).continuous.comp
      (continuous_const.prodMk continuous_id))
    (logPullback_periodic u b) ∈ realBoundarySubspace
  exact periodicTrace_mem_realBoundarySubspace
    (fun θ => logPullback u (b, θ))
    ((contDiff_logPullback hu).continuous.comp
      (continuous_const.prodMk continuous_id))
    (logPullback_periodic u b)

end ArithCoh.Archimedean.WentworthCollar

namespace ArithCoh.Archimedean
open WentworthCircle WentworthCollar

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance harmonicRealFullDensityTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- The ACTUAL globally smooth scalar's real geometric circle trace
belongs to the exact closed real-valued Haar-L² boundary subspace,
with no complexification of the actual original trace. -/
theorem complexFibreOriginalSmoothRealTrace_mem_realBoundarySubspace
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreSmoothScalarRealCircleTraceAt
      C σ hSmooth j b hBj f ∈ realBoundarySubspace :=
  roundDiskTrace_mem_realBoundarySubspace
    (complexFibreScalarRealDiskField C σ hSmooth
      (complexFibreSmoothScalarRealPart C σ hSmooth f) j b hBj)
    (complexFibreScalarRealDiskField_smooth C σ hSmooth
      (complexFibreSmoothScalarRealPart C σ hSmooth f) j b hBj) b

/-- EXACT density:
the closure in the actual COMPLEX boundary Hilbert norm of the traces
of original globally smooth REAL harmonic exteriors of the actual
punctured compact complex fibre equals the genuine CLOSED REAL-valued
Haar-L² boundary subspace, including both Fourier signs and zero mode.

All witnesses use the original constrained Dirichlet minimizer,
actual smooth cutoff realization, proved annular trace locality,
and original global smooth Fourier coordinate tests.
-/
theorem complexFibreActualSmoothHarmonicExteriorRealTrace_closure_eq
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    closure (complexFibreActualSmoothRealHarmonicExteriorTraceSet
      C σ hSmooth P A j b hBj) =
      (realBoundarySubspace : Set WentworthCircle.H) := by
  apply Set.Subset.antisymm
  · apply closure_minimal
    · rintro v ⟨a, r, har, hrb, f, _, rfl⟩
      exact complexFibreOriginalSmoothRealTrace_mem_realBoundarySubspace
        C σ hSmooth P A j b hBj f
    · exact realBoundarySubspace_isClosed
  · exact complexFibreActualSmoothHarmonicExteriorRealTrace_dense
      C σ hSmooth P A j b hBj

end ArithCoh.Archimedean
end
