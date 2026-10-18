module

public import RequestProject.Archimedean.ComplexFibreScalarDirichletExteriorRealization
public import RequestProject.Archimedean.ComplexFibreExteriorCutoffRealTraceLocality

set_option autoImplicit false

/-!
# Original Euler minimizers: one smooth harmonic exterior and fixed-outer trace

For EVERY actual original disk-constrained Euler minimizer g at radius a,
and every a<r<c, the previously proved exterior smooth cutoff realization
produces an ORIGINAL globally smooth scalar F whose real projection is
harmonic outside r and whose true Haar L² circle trace at c equals
the completed real trace of g on that SAME circle.

The equality uses the actual cutoff=1 on a strict open annulus, literal
scalar-area L² restriction, and already proved trace locality. It is not
a supplied continuation-map comparison or a false assertion that F is
smooth/harmonic at the constrained boundary a.

No Lean compilation or kernel audit has been run for this source.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

local instance eulerSmoothFixedOuterTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H

local instance eulerSmoothFixedOuterNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- The genuine Euler minimizer's fixed OUTER circle is represented
by an original globally smooth real harmonic exterior scalar, with
the equality of its true circle Haar trace proved from the actual
original area-L² cutoff identity. This holds for any Euler solution,
without assuming uniqueness of the completed graph representative. -/
theorem exists_complexFibreEuler_realSmoothExterior_fixedOuterTrace
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a r c : ℝ) (har : a < r) (hrc : r < c)
    (hCj : Metric.closedBall (0 : ℂ) (Real.exp c) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (g : G)
    (hEuler : ∀ w : complexFibreScalarDirichletVariations
        C σ hSmooth P A j a,
      inner ℂ (D g) (D (w : G)) = 0) :
    ∃ F : complexFibreSmoothScalarSubmodule C σ hSmooth,
      complexFibreSmoothScalarRealPart C σ hSmooth F ∈
        complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j r ∧
      complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j c hCj F =
        complexFibreIntegratedRealCircleTraceAt
          C σ hSmooth P A j c hCj g := by
  let hRj : Metric.closedBall (0 : ℂ) (Real.exp r) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
    (Metric.closedBall_subset_closedBall
      (Real.exp_le_exp.mpr hrc.le)).trans hCj
  obtain ⟨χ, F, _hSupp, hOne, _hReal, hProduct, hHarm⟩ :=
    complexFibreScalarDirichletEuler_exterior_realization
      C σ hSmooth P A j a r har hRj g hEuler
  let t : ℝ := (r + c) / 2
  have hrt : r < t := by dsimp [t]; linarith
  have htc : t < c := by dsimp [t]; linarith
  have hTrace :
      complexFibreIntegratedRealCircleTraceAt
        C σ hSmooth P A j c hCj g =
      complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j c hCj F :=
    complexFibreExteriorCutoff_realCircleTrace_eq_smooth
      C σ hSmooth P A j r t c hrt htc hCj
      g χ F hOne hProduct
  exact ⟨F, hHarm, hTrace.symm⟩

end ArithCoh.Archimedean
end
