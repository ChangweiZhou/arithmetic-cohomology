module

public import RequestProject.Archimedean.ComplexFibreCompletedRadialDerivativeEnergy
public import RequestProject.Archimedean.ComplexFibreScalarDirichletStability

set_option autoImplicit false

/-!
# Quantitative real exterior-boundary trace approximation by genuine
# disk-constrained Dirichlet minimizers on the original completed graph

The original minimizer g for datum f has (g-f) in the genuine
disk-vanishing variation submodule. The proved original real
single-circle trace of this difference is zero at the INNER circle.
The sharp derivative-seminorm radial estimate controls its OUTER
circle trace, and the genuine Dirichlet projection supplies the
factor-two derivative stability bound.

Result: for any a<b, the actual constrained minimizer trace at b
differs from the original datum's real trace at b by at most
(8/pi)*(b-a)*‖D f‖² in squared probability-Haar L² norm.

This is an intrinsic real-trace approximation on the original global
Hilbert graph; it is NOT yet a density theorem for the original smooth
harmonic exterior realization until actual cutoff-trace locality is
identified with this completed trace.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance outerRealTraceApproxTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local instance outerRealTraceApproxNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- Any actual graph variation that vanishes in scalar-area L² on
the prescribed OPEN disk also has OUTER real trace bounded purely
by the genuine dbar derivative energy. The inner boundary trace
vanishes by the previously proved geometric theorem. -/
theorem complexFibreScalarDirichletVariation_outerRealTrace_derivative_sq_le
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : G)
    (hv : v ∈ complexFibreScalarDirichletVariations
      C σ hSmooth P A j a) :
    ‖complexFibreIntegratedRealCircleTraceAt
      C σ hSmooth P A j b hBj v‖ ^ 2 ≤
        (2 * Real.pi)⁻¹ * ((b - a) *
          (4 * ‖complexFibreIntegratedGlobalGraphDerivative
            C σ hSmooth O P A H v‖ ^ 2)) := by
  let hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
    (Metric.closedBall_subset_closedBall
      (Real.exp_le_exp.mpr hab.le)).trans hBj
  have hz :=
    complexFibreScalarDirichletVariation_boundaryRealTrace_zero
      C σ hSmooth P A j a hAj v hv
  have h :=
    complexFibreIntegratedRealCircleTrace_sub_derivative_sq_le
      C σ hSmooth P A j a b hab hBj v
  rw [hz, sub_zero] at h
  exact h

/-- The actual constrained Dirichlet minimizer's outer real trace
approximates that of EVERY original completed graph datum. The
estimate uses only its genuine completed dbar energy, with the
exact 8/pi factor arising from the radial bound and the factor-two
energy-minimizer stability. No trace density is a premise. -/
theorem exists_complexFibreScalarDirichletMinimizer_outerRealTrace_approx
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : G) :
    ∃ g : G,
      complexFibreScalarDiskRestriction C σ hSmooth P A j a g =
        complexFibreScalarDiskRestriction C σ hSmooth P A j a f ∧
      (∀ w : complexFibreScalarDirichletVariations
          C σ hSmooth P A j a,
        inner ℂ
          (complexFibreIntegratedGlobalGraphDerivative
            C σ hSmooth O P A H g)
          (complexFibreIntegratedGlobalGraphDerivative
            C σ hSmooth O P A H (w : G)) = 0) ∧
      ‖complexFibreIntegratedRealCircleTraceAt
          C σ hSmooth P A j b hBj g -
        complexFibreIntegratedRealCircleTraceAt
          C σ hSmooth P A j b hBj f‖ ^ 2 ≤
        (2 * Real.pi)⁻¹ * ((b - a) *
          (16 * ‖complexFibreIntegratedGlobalGraphDerivative
            C σ hSmooth O P A H f‖ ^ 2)) := by
  let R := complexFibreScalarDiskRestriction C σ hSmooth P A j a
  let D := complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H
  let T := complexFibreIntegratedRealCircleTraceAt C σ hSmooth P A j b hBj
  obtain ⟨g, hR, hEuler, hDiff⟩ :=
    complexFibreScalarDirichletMinimizer_difference_bound
      C σ hSmooth P A j a f
  have hv : g - f ∈ complexFibreScalarDirichletVariations
      C σ hSmooth P A j a := by
    change R (g - f) = 0
    rw [map_sub, sub_eq_zero]
    exact hR
  have hOuter :=
    complexFibreScalarDirichletVariation_outerRealTrace_derivative_sq_le
      C σ hSmooth P A j a b hab hBj (g - f) hv
  have hDsq :
      ‖D (g - f)‖ ^ 2 ≤ 4 * ‖D f‖ ^ 2 := by
    have hs := (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _))).mpr hDiff
    nlinarith
  have hPos : 0 ≤ (2 * Real.pi)⁻¹ * (b - a) := by
    positivity
  have hRight :
      (2 * Real.pi)⁻¹ * ((b - a) * (4 * ‖D (g - f)‖ ^ 2)) ≤
      (2 * Real.pi)⁻¹ * ((b - a) * (16 * ‖D f‖ ^ 2)) := by
    have hmul := mul_le_mul_of_nonneg_left hDsq
      (mul_nonneg hPos (by norm_num : (0 : ℝ) ≤ 4))
    nlinarith
  refine ⟨g, hR, hEuler, ?_⟩
  change ‖T g - T f‖ ^ 2 ≤ _
  rw [← map_sub]
  exact hOuter.trans hRight

end ArithCoh.Archimedean
end
