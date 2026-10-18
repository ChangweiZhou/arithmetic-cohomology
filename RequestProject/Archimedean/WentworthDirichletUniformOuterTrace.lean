module

public import RequestProject.Archimedean.ComplexFibreCompletedRadialDerivativeEnergy
public import RequestProject.Archimedean.ComplexFibreScalarDirichletMinimizer
public import RequestProject.Archimedean.ComplexFibreIntegratedRealSingleTrace
public import RequestProject.Archimedean.ComplexFibreDirichletInnerRealTraceZero

set_option autoImplicit false

/-!
# Uniform genuine outer-circle L² bound for actual Dirichlet minimizers

This is the missing FIXED-OUTER-TRACE bound for the Wentworth
harmonic-annulus high-frequency strategy.

Fix d<c, an original smooth scalar f and one original chart.
For every shrinking constrained disk radius a in (d,c), choose its
ACTUAL geometric Euler minimizer g_a. On the fixed inner circle d
its completed REAL Haar trace equals f's true original trace,
since g_a-f vanishes on the whole original disk of radius exp(a).
The previously proved completed real radial trace-difference bound
controls the fixed outer circle c using ONLY the minimizer's dbar
derivative norm, which is at most that of the fixed original f.

Consequently a SINGLE explicit M(f,d,c) bounds the genuine
outer L² trace of ALL these different minimizers. This is a
geometric producer, not a supplied uniform-bound premise.
It avoids postulating a global Poincaré inequality or uniform
full-graph norm for the differences.

Remaining geometric step: identify smooth collar traces of g_a
up to the inner constrained radius and transport its finite
Fourier coefficients, then attach the frequency-domain H² estimate
to the fixed-outer L² bound and upgrade to the actual DtN graph.

Source-only candidate; no Lean compilation or kernel audit.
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

local instance uniformOuterTraceTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H

local instance uniformOuterTraceNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- The ACTUAL original disk Dirichlet minimizers g_a have a UNIFORM
completed real Haar L² trace bound at the SAME fixed outer radius c
for all d<a<c.

The explicit constant depends only on the fixed smooth datum,
one fixed inner anchoring circle d, one fixed outer circle c,
and the original global dbar derivative. Neither g_a nor a
appears in it. -/
theorem exists_complexFibreDirichletMinimizer_uniform_fixedOuterRealTrace
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (d c : ℝ) (hdc : d < c)
    (hCj : Metric.closedBall (0 : ℂ) (Real.exp c) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (a : ℝ), d < a → a < c →
      ∃ g : G,
        g - complexFibreScalarEnergyGraphOfSmooth
          C σ hSmooth P A f ∈
            complexFibreScalarDirichletVariations
              C σ hSmooth P A j a ∧
        (∀ w : complexFibreScalarDirichletVariations
            C σ hSmooth P A j a,
          inner ℂ
            (complexFibreIntegratedGlobalGraphDerivative
              C σ hSmooth O P A H g)
            (complexFibreIntegratedGlobalGraphDerivative
              C σ hSmooth O P A H (w : G)) = 0) ∧
        ‖complexFibreIntegratedRealCircleTraceAt
          C σ hSmooth P A j c hCj g‖ ≤ M := by
  let F : G := complexFibreScalarEnergyGraphOfSmooth
    C σ hSmooth P A f
  let D := complexFibreIntegratedGlobalGraphDerivative
    C σ hSmooth O P A H
  let hDj : Metric.closedBall (0 : ℂ) (Real.exp d) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
    (Metric.closedBall_subset_closedBall
      (Real.exp_le_exp.mpr hdc.le)).trans hCj
  let Td := complexFibreIntegratedRealCircleTraceAt
    C σ hSmooth P A j d hDj
  let Tc := complexFibreIntegratedRealCircleTraceAt
    C σ hSmooth P A j c hCj
  let K : ℝ := (2 * Real.pi)⁻¹ * ((c - d) * 4)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let M : ℝ := ‖Td F‖ + Real.sqrt K * ‖D F‖
  have hM : 0 ≤ M :=
    add_nonneg (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  refine ⟨M, hM, ?_⟩
  intro a hda hac
  obtain ⟨g, hVar, hEuler, hDer⟩ :=
    complexFibreScalarDirichletMinimizer_smooth_exists
      C σ hSmooth P A j a f
  have hz : Td (g - F) = 0 := by
    exact complexFibreScalarDirichletVariation_innerRealTrace_zero
      C σ hSmooth P A j a d hda hDj (g - F) hVar
  have hTd : Td g = Td F := by
    rw [map_sub, sub_eq_zero] at hz
    exact hz
  have hSqDer : ‖D g‖ ^ 2 ≤ ‖D F‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hDer
  have hTrace :
      ‖Tc g - Td g‖ ^ 2 ≤
        (2 * Real.pi)⁻¹ * ((c - d) * (4 * ‖D g‖ ^ 2)) :=
    complexFibreIntegratedRealCircleTrace_sub_derivative_sq_le
      C σ hSmooth P A j d c hdc hCj g
  have hCoefficient : 0 ≤ (2 * Real.pi)⁻¹ * (c - d) := by positivity
  have hSq :
      ‖Tc g - Td g‖ ^ 2 ≤ K * ‖D F‖ ^ 2 := by
    calc
      _ ≤ (2 * Real.pi)⁻¹ * ((c - d) *
          (4 * ‖D g‖ ^ 2)) := hTrace
      _ = ((2 * Real.pi)⁻¹ * (c - d)) * (4 * ‖D g‖ ^ 2) := by ring
      _ ≤ ((2 * Real.pi)⁻¹ * (c - d)) * (4 * ‖D F‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hSqDer (by norm_num)) hCoefficient
      _ = K * ‖D F‖ ^ 2 := by dsimp [K]; ring
  have hRt :
      (Real.sqrt K * ‖D F‖) ^ 2 =
        K * ‖D F‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hK]
  have hBound : ‖Tc g - Td g‖ ≤ Real.sqrt K * ‖D F‖ := by
    apply (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mpr
    rw [hRt]
    exact hSq
  refine ⟨g, hVar, hEuler, ?_⟩
  calc
    ‖Tc g‖ = ‖(Tc g - Td g) + Td g‖ := by
      rw [sub_add_cancel]
    _ ≤ ‖Tc g - Td g‖ + ‖Td g‖ := norm_add_le _ _
    _ ≤ Real.sqrt K * ‖D F‖ + ‖Td F‖ := by
      rw [hTd]
      exact add_le_add_right hBound _
    _ = M := by dsimp [M]; ring

end ArithCoh.Archimedean
end
