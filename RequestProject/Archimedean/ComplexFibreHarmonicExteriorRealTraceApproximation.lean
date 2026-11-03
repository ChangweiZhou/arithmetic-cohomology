module

public import RequestProject.Archimedean.ComplexFibreExteriorCutoffRealTraceLocality
public import RequestProject.Archimedean.ComplexFibreDirichletOuterRealTraceApproximation

set_option autoImplicit false

/-!
# Actual harmonic exterior realization has the completed minimizer's trace

The constructed constrained Euler minimizer has a genuine globally
smooth real harmonic exterior realization with exact scalar-area
multiplier equality. The proved local annular trace identity identifies
the completed minimizer's boundary value with this ORIGINAL smooth
harmonic field on any circle chosen strictly outside the exterior
cutoff threshold. This is the direct geometric closure step toward
Wentworth Proposition 3.5.

No assumed elliptic boundary trace or continuation map is provided.
The radii satisfy a < r < c < b and the outer closed coordinate disk
is contained in the original chart.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance harmonicExteriorTraceTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H
local instance harmonicExteriorTraceGraphNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- An actual constrained Euler minimizer admits a genuine original
global smooth real harmonic exterior field F whose ordinary circle
trace is EXACTLY the original completed minimizer trace at radius b.
The locality theorem connects the scalar-area multiplier equation to
this exact equality. -/
theorem complexFibreScalarDirichletEuler_smoothExteriorTrace_exists
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a r c b : ℝ)
    (har : a < r) (hrc : r < c) (hcb : c < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (g : G)
    (hEuler : ∀ w : complexFibreScalarDirichletVariations
        C σ hSmooth P A j a,
      inner ℂ (D g) (D (w : G)) = 0) :
    ∃ F : complexFibreSmoothScalarSubmodule C σ hSmooth,
      complexFibreSmoothScalarRealPart C σ hSmooth F ∈
        complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j r ∧
      complexFibreIntegratedRealCircleTraceAt
        C σ hSmooth P A j b hBj g =
        complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j b hBj F := by
  have hrb : r < b := hrc.trans hcb
  have hRj : Metric.closedBall (0 : ℂ) (Real.exp r) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
    (Metric.closedBall_subset_closedBall
      (Real.exp_le_exp.mpr hrb.le)).trans hBj
  obtain ⟨χ, F, _, hone, _, hF, hHarm⟩ :=
    complexFibreScalarDirichletEuler_exterior_realization
      C σ hSmooth P A j a r har hRj g hEuler
  refine ⟨F, hHarm, ?_⟩
  exact complexFibreExteriorCutoff_realCircleTrace_eq_smooth
    C σ hSmooth P A j r c b hrc hcb hBj g χ F hone hF

/-- A TRUE smooth harmonic exterior, rather than only an abstract
completed Dirichlet minimizer trace, approximates the original datum
at the outer circle. The precise error is the sharp existing
(8/pi)*(b-a)*‖D f‖² real Haar-L² estimate.
Here the original harmonicity is on the exterior of radius exp(r). -/
theorem complexFibreScalarDirichletSmoothExteriorTrace_approx_exists
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a r c b : ℝ)
    (har : a < r) (hrc : r < c) (hcb : c < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : G) :
    ∃ F : complexFibreSmoothScalarSubmodule C σ hSmooth,
      complexFibreSmoothScalarRealPart C σ hSmooth F ∈
        complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j r ∧
      ‖complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j b hBj F -
        complexFibreIntegratedRealCircleTraceAt
          C σ hSmooth P A j b hBj f‖ ^ 2 ≤
        (2 * Real.pi)⁻¹ * ((b - a) *
          (16 * ‖D f‖ ^ 2)) := by
  have hab : a < b := har.trans (hrc.trans hcb)
  obtain ⟨g, _, hEuler, hApprox⟩ :=
    exists_complexFibreScalarDirichletMinimizer_outerRealTrace_approx
      C σ hSmooth P A j a b hab hBj f
  obtain ⟨F, hHarm, hTrace⟩ :=
    complexFibreScalarDirichletEuler_smoothExteriorTrace_exists
      C σ hSmooth P A j a r c b har hrc hcb hBj g hEuler
  refine ⟨F, hHarm, ?_⟩
  rw [← hTrace]
  exact hApprox

end ArithCoh.Archimedean
end
