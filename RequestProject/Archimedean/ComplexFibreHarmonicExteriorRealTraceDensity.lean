module

public import RequestProject.Archimedean.ComplexFibreOriginalRealTraceDensity
public import RequestProject.Archimedean.ComplexFibreHarmonicExteriorRealTraceClosure

set_option autoImplicit false

/-!
# Genuine smooth HARMONIC exterior real traces are dense in true REAL Haar L²

Two independently constructed mechanisms are combined:
(1) every real-valued boundary datum in the actual Haar-L² subspace
    lies in the closure of ORIGINAL globally smooth scalar traces,
    proved using genuine real Fourier components and the real
    projection of Mathlib's actual Fourier Hilbert basis;
(2) every original globally smooth scalar trace lies in the
    closure of the original ACTUAL smooth harmonic exterior traces,
    proved from the original constrained Dirichlet minimizer, smooth
    exterior realization, cutoff locality, and the quantitative
    O(sqrt(b-a)) trace approximation.

No complex-span-to-real-density shortcut, external Dirichlet boundary
operator, or unproved boundary Sobolev theorem is inserted.

This establishes the REAL density gate of Wentworth §3 at the level
of explicit theorem statements and proof terms. Separate
complexification, comparison of geometric DtN operators, and
the determinant/bosonization stages remain.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean
open WentworthCircle

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance harmonicRealDensityTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local instance harmonicRealDensityGraphNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- The actual smooth harmonic exterior trace set, with genuine
original real exterior harmonicity and genuine smooth circle values.
Each witness chooses an original constrained disk radius a, an
exterior harmonicity threshold r between a and b, and the actual
original global smooth scalar F. -/
def complexFibreActualSmoothRealHarmonicExteriorTraceSet
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    Set WentworthCircle.H :=
  {v | ∃ (a r : ℝ), a < r ∧ r < b ∧
    ∃ F : complexFibreSmoothScalarSubmodule C σ hSmooth,
      complexFibreSmoothScalarRealPart C σ hSmooth F ∈
        complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j r ∧
      v = complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j b hBj F}

/-- Every original globally smooth real circle trace is in the
closure of genuine smooth real harmonic exterior traces, by the
actual minimizer approximation and original cutoff trace locality. -/
theorem complexFibreOriginalSmoothRealTrace_mem_closure_harmonicExterior
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j b hBj f ∈
      closure (complexFibreActualSmoothRealHarmonicExteriorTraceSet
        C σ hSmooth P A j b hBj) := by
  have hg :=
    complexFibreIntegratedRealTrace_mem_closure_smooth_harmonic_exteriors
      C σ hSmooth P A j b hBj
      (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f)
  rw [complexFibreIntegratedRealCircleTraceAt_ofSmooth] at hg
  exact hg

/-- The FULL original REAL Haar-L² boundary space lies in the
norm closure of traces of genuinely smooth harmonic exteriors of
the original punctured complex fibre. This conclusion is for the
actual real-valued part of H, NOT its entire complexification. -/
theorem complexFibreActualSmoothHarmonicExteriorRealTrace_dense
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (WentworthCircle.realBoundarySubspace : Set WentworthCircle.H) ⊆
      closure (complexFibreActualSmoothRealHarmonicExteriorTraceSet
        C σ hSmooth P A j b hBj) := by
  have hSub : Set.range
      (complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j b hBj) ⊆
      closure (complexFibreActualSmoothRealHarmonicExteriorTraceSet
        C σ hSmooth P A j b hBj) := by
    rintro v ⟨f, rfl⟩
    exact complexFibreOriginalSmoothRealTrace_mem_closure_harmonicExterior
      C σ hSmooth P A j b hBj f
  have hClose :
      closure (Set.range
        (complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j b hBj)) ⊆
      closure (complexFibreActualSmoothRealHarmonicExteriorTraceSet
        C σ hSmooth P A j b hBj) :=
    closure_minimal hSub isClosed_closure
  exact (realBoundarySubspace_subset_closure_originalSmoothRealTrace
    C σ hSmooth j b hBj).trans hClose

end ArithCoh.Archimedean
end
