module

public import RequestProject.Archimedean.WentworthDirichletEulerEnergyBound
public import RequestProject.Archimedean.ComplexFibreDirichletOuterRealTraceApproximation

set_option autoImplicit false

/-!
# SAME actual original Euler solution has quantitative target L² approximation

The earlier Dirichlet minimizer theorem constructed a chosen solution
with O(sqrt(b-a)) real Haar trace approximation. The Wentworth
Fourier H² producer, however, uses a *different*, Fourier-supported
Euler witness. We prove the SAME bound for EVERY Euler solution g
with the original fixed disk data f, without requiring uniqueness of
its global completed graph element.

Indeed g-f vanishes on the original constrained disk and its inner
circle trace is zero. The existing completed radial derivative
inequality gives the outer trace bound, while the genuine Euler energy
comparison gives ||D(g-f)|| ≤ 2||Df||.

The exact squared probability-Haar estimate is:
  ||Tr_b(g)-Tr_b(f)||² <=
      (2π)^(-1) (b-a) 16 ||D f||².

No abstract exterior boundary-value theorem or Poisson operator is
postulated. Source-only; no Lean/lake compilation or axiom audit.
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

local instance everyEulerTargetApproxTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H

local instance everyEulerTargetApproxNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- Original geometric Euler solutions, including any Fourier-supported
witness, have the same sharp real-L² circle error relative to their
ORIGINAL prescribed completed disk datum. Constants and negative
frequencies are included without a mean-zero hypothesis. -/
theorem complexFibreDirichletEveryEuler_targetRealTrace_error_sq_le
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f g : G)
    (hVar : g - f ∈
      complexFibreScalarDirichletVariations C σ hSmooth P A j a)
    (hEuler : ∀ w : complexFibreScalarDirichletVariations
        C σ hSmooth P A j a,
      inner ℂ (D g) (D (w : G)) = 0) :
    ‖complexFibreIntegratedRealCircleTraceAt
        C σ hSmooth P A j b hBj g -
      complexFibreIntegratedRealCircleTraceAt
        C σ hSmooth P A j b hBj f‖ ^ 2 ≤
        (2 * Real.pi)⁻¹ *
          ((b - a) * (16 * ‖D f‖ ^ 2)) := by
  let T := complexFibreIntegratedRealCircleTraceAt
    C σ hSmooth P A j b hBj
  have hDg : ‖D g‖ ≤ ‖D f‖ :=
    complexFibreScalarDirichletEuler_derivative_norm_le
      C σ hSmooth P A j a f g hVar hEuler
  have hDifference : ‖D (g - f)‖ ≤ 2 * ‖D f‖ := by
    calc
      ‖D (g - f)‖ = ‖D g - D f‖ := by rw [map_sub]
      _ ≤ ‖D g‖ + ‖D f‖ := norm_sub_le _ _
      _ ≤ 2 * ‖D f‖ := by linarith
  have hDifferenceSq :
      ‖D (g - f)‖ ^ 2 ≤ 4 * ‖D f‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _))).mpr
        (by convert hDifference using 1 <;> ring)
  have hTrace :=
    complexFibreScalarDirichletVariation_outerRealTrace_derivative_sq_le
      C σ hSmooth P A j a b hab hBj (g - f) hVar
  have hWeight : 0 ≤ (2 * Real.pi)⁻¹ * ((b - a) * 4) := by
    positivity
  calc
    ‖T g - T f‖ ^ 2 = ‖T (g - f)‖ ^ 2 := by rw [map_sub]
    _ ≤ (2 * Real.pi)⁻¹ *
         ((b - a) * (4 * ‖D (g - f)‖ ^ 2)) := hTrace
    _ = ((2 * Real.pi)⁻¹ * ((b - a) * 4)) *
         ‖D (g - f)‖ ^ 2 := by ring
    _ ≤ ((2 * Real.pi)⁻¹ * ((b - a) * 4)) *
         (4 * ‖D f‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hDifferenceSq hWeight
    _ = (2 * Real.pi)⁻¹ *
         ((b - a) * (16 * ‖D f‖ ^ 2)) := by ring

end ArithCoh.Archimedean
end
