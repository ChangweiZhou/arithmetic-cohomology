module

public import RequestProject.Archimedean.ComplexFibreExteriorCutoffRealTraceLocality
public import RequestProject.Archimedean.ComplexFibreDirichletOuterRealTraceApproximation

set_option autoImplicit false

/-!
# The genuine geometric smooth harmonic exterior realizes the minimizing trace

The previously proved actual Dirichlet minimizer lives in the completed
original integrated graph. A separate original-geometry theorem realizes
its exterior restriction as an ORIGINAL globally smooth scalar F on the
compact curve, whose REAL part is harmonic outside an intermediate
coordinate disk.

The completed annular real-trace locality theorem identifies the
outer trace of this F with that of the minimizer. Combining it with
the sharp minimizer trace bound produces an honest smooth HARMONIC
exterior approximation, not only a trace of a completed graph element.

No external boundary-value theorem, model DtN operator, or abstract
harmonic trace-density assumption is used.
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
local instance realExteriorTraceApproxTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance realExteriorTraceApproxMeasurable :
    MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance realExteriorTraceApproxBorel :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local notation "D" =>
  complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H
local instance realExteriorTraceApproxNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- Every actual completed datum admits an ORIGINAL smooth real harmonic
exterior realization of an ORIGINAL constrained Dirichlet minimizer,
whose real trace on the fixed outer geometric circle approximates the
datum with the exact derivative-seminorm factor 8/pi.

The realization is harmonic on the complement of a genuine coordinate
disk of radius exp r, with a<r<b; its cutoff is one near that exterior,
and its ORIGINAL scalar-area L² class equals the cutoff times the
minimizer's original completed input. -/
theorem exists_complexFibreSmoothHarmonicExterior_realTrace_approx
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : G) :
    ∃ r : ℝ, a < r ∧ r < b ∧
      ∃ g : G,
        complexFibreScalarDiskRestriction C σ hSmooth P A j a g =
          complexFibreScalarDiskRestriction C σ hSmooth P A j a f ∧
        (∀ w : complexFibreScalarDirichletVariations C σ hSmooth P A j a,
          inner ℂ (D g) (D (w : G)) = 0) ∧
        ∃ χ F : complexFibreSmoothScalarSubmodule C σ hSmooth,
          (∀ᶠ p in 𝓝ˢ
            ((complexFibreLineFrameChart C σ hSmooth O j).symm ''
              Metric.ball (0 : ℂ) (Real.exp r))ᶜ,
                χ.val p = 1) ∧
          complexFibreSmoothScalarToAreaL2 C σ hSmooth P A F =
            complexFibreScalarAreaL2Multiplier C σ hSmooth P A χ
              (complexFibreScalarEnergyInput C σ hSmooth P A g) ∧
          complexFibreSmoothScalarRealPart C σ hSmooth F ∈
            complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j r ∧
          complexFibreIntegratedRealCircleTraceAt
            C σ hSmooth P A j b hBj g =
            complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j b hBj F ∧
          ‖complexFibreSmoothScalarRealCircleTraceAt
              C σ hSmooth j b hBj F -
            complexFibreIntegratedRealCircleTraceAt
              C σ hSmooth P A j b hBj f‖ ^ 2 ≤
            (2 * Real.pi)⁻¹ * ((b - a) * (16 * ‖D f‖ ^ 2)) := by
  let r : ℝ := (a + b) / 2
  let c : ℝ := (r + b) / 2
  have har : a < r := by dsimp [r]; linarith
  have hrb : r < b := by dsimp [r]; linarith
  have hrc : r < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  have hRj : Metric.closedBall (0 : ℂ) (Real.exp r) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
    (Metric.closedBall_subset_closedBall
      (Real.exp_le_exp.mpr hrb.le)).trans hBj
  obtain ⟨g, hR, hEuler, hApprox⟩ :=
    exists_complexFibreScalarDirichletMinimizer_outerRealTrace_approx
      C σ hSmooth P A j a b hab hBj f
  have hVar : g - f ∈ complexFibreScalarDirichletVariations
      C σ hSmooth P A j a := by
    change complexFibreScalarDiskRestriction C σ hSmooth P A j a (g - f) = 0
    rw [map_sub, sub_eq_zero]
    exact hR
  obtain ⟨χ, F, _hχsupport, hOne, _hReal, hF, hHarm⟩ :=
    complexFibreScalarDirichletEuler_exterior_realization
      C σ hSmooth P A j a r har hRj g hEuler
  have hTrace :
      complexFibreIntegratedRealCircleTraceAt
        C σ hSmooth P A j b hBj g =
      complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j b hBj F :=
    complexFibreExteriorCutoff_realCircleTrace_eq_smooth
      C σ hSmooth P A j r c b hrc hcb hBj g χ F hOne hF
  refine ⟨r, har, hrb, g, hR, hEuler, χ, F,
    hOne, hF, hHarm, hTrace, ?_⟩
  rw [← hTrace]
  exact hApprox

/-- The genuine smooth harmonic exterior F, rather than an abstract
completed trace, can itself approximate the original completed real
circle trace as closely as the ORIGINAL radius gap permits. -/
theorem exists_complexFibreSmoothHarmonicExterior_realTrace_approx_short
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : G) :
    ∃ r : ℝ, a < r ∧ r < b ∧
      ∃ F : complexFibreSmoothScalarSubmodule C σ hSmooth,
        complexFibreSmoothScalarRealPart C σ hSmooth F ∈
          complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j r ∧
        ‖complexFibreSmoothScalarRealCircleTraceAt
            C σ hSmooth j b hBj F -
          complexFibreIntegratedRealCircleTraceAt
            C σ hSmooth P A j b hBj f‖ ^ 2 ≤
          (2 * Real.pi)⁻¹ * ((b - a) * (16 * ‖D f‖ ^ 2)) := by
  obtain ⟨r, har, hrb, g, hR, hEuler, χ, F,
      hOne, hF, hHarm, hTrace, hApprox⟩ :=
    exists_complexFibreSmoothHarmonicExterior_realTrace_approx
      C σ hSmooth P A j a b hab hBj f
  exact ⟨r, har, hrb, F, hHarm, hApprox⟩

end ArithCoh.Archimedean
end
