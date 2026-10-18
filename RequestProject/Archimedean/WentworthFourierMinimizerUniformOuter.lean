module

public import RequestProject.Archimedean.WentworthDirichletEveryEulerOuterBound
public import RequestProject.Archimedean.WentworthOriginalFourierModeSupport

set_option autoImplicit false

/-!
# Actual Fourier-supported Euler minimizers with a UNIFORM outer trace bound

For one FIXED real cosine/sine Fourier component n on the original
compact surface, prescribe the smooth globally constructed Fourier
scalar on the chart disk at target radius b. For every constrained
radius a strictly between fixed d<b, the original Euler minimizer
has inner trace exp((a-b)|n|) times the TRUE real Haar Fourier mode.

Crucially, the SAME chosen Euler minimizer also has a uniform
completed Haar-L² trace on the FIXED OUTER circle c>b. The bound
does not depend on a. This is obtained using the previously proved
original trace uniqueness, not an extra uniform boundedness premise.

Only finite Fourier support at the true completed inner boundary is
asserted. Comparison with the smooth exterior harmonic germ up to
that boundary, and the normal trace limit needed for the original
H¹ graph core, remain separate geometric tasks.

Source-only proof; no Lean compiler or recursive axiom audit was run.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

open WentworthCircle WentworthCollar

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

local instance fourierUniformOuterTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H

local instance fourierUniformOuterNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- The ACTUAL original smooth prescribed Fourier datum yields, at
EVERY constrained radius a∈(d,b), an original Euler minimizer
with exact signed Fourier support on its own inner boundary AND
a common full real-Haar L² bound at one fixed outer circle c>b.

The upper bound comes from genuine minimizer comparison and energy,
not from artificially imposing regularity on the solution. -/
theorem exists_complexFibreFourierEuler_uniformOuter
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (d b c : ℝ) (hdb : d < b) (hbc : b < c)
    (hCj : Metric.closedBall (0 : ℂ) (Real.exp c) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (L : ℂ →L[ℝ] ℝ) (n : ℤ)
    (hSupport : ∀ k : ℤ, k ≠ n → k ≠ -n →
      coeff (modePartH L n) k = 0) :
    let hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
      (Metric.closedBall_subset_closedBall
        (Real.exp_le_exp.mpr hbc.le)).trans hCj
    let f := complexFibreRealFourierSmoothScalar
      C σ hSmooth j b hBj L n
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (a : ℝ) (hda : d < a) (hab : a < b),
      let hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
        (complexFibreLineFrameChart C σ hSmooth O j).target :=
        (Metric.closedBall_subset_closedBall
          (Real.exp_le_exp.mpr hab.le)).trans hBj
      ∃ g : G,
        g - complexFibreScalarEnergyGraphOfSmooth
          C σ hSmooth P A f ∈
            complexFibreScalarDirichletVariations
              C σ hSmooth P A j a ∧
        (∀ w : complexFibreScalarDirichletVariations
            C σ hSmooth P A j a,
          inner ℂ (D g) (D (w : G)) = 0) ∧
        (complexFibreIntegratedRealCircleTraceAt
          C σ hSmooth P A j a hAj g =
          (Real.exp (a - b) ^ n.natAbs : ℝ) • modePartH L n) ∧
        (∀ k : ℤ, k ≠ n → k ≠ -n →
          coeff (complexFibreIntegratedRealCircleTraceAt
            C σ hSmooth P A j a hAj g) k = 0) ∧
        ‖complexFibreIntegratedRealCircleTraceAt
          C σ hSmooth P A j c hCj g‖ ≤ M := by
  dsimp only
  let hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
    (complexFibreLineFrameChart C σ hSmooth O j).target :=
      (Metric.closedBall_subset_closedBall
        (Real.exp_le_exp.mpr hbc.le)).trans hCj
  let f := complexFibreRealFourierSmoothScalar
    C σ hSmooth j b hBj L n
  obtain ⟨M, hM, hAll⟩ :=
    exists_complexFibreDirichlet_uniform_outer_bound_for_every_Euler
      C σ hSmooth P A j d c (hdb.trans hbc) hCj f
  refine ⟨M, hM, ?_⟩
  intro a hda hab
  obtain ⟨g, hVar, hEuler, hMode, hTail⟩ :=
    exists_complexFibreDirichletFourierMinimizer_inner_mode_support
      C σ hSmooth P A j a b hab hBj L n hSupport
  have hOuter :
      ‖complexFibreIntegratedRealCircleTraceAt
          C σ hSmooth P A j c hCj g‖ ≤ M :=
    hAll a hda (hab.trans hbc) g hVar hEuler
  exact ⟨g, hVar, hEuler, hMode, hTail, hOuter⟩

/-- Original cosine tests get the real two-sign construction and
one uniform fixed-outer-circle L² bound, without an assumed
Poisson operator or external boundary-value theorem. -/
theorem exists_complexFibreCosineEuler_uniformOuter
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (d b c : ℝ) (hdb : d < b) (hbc : b < c)
    (hCj : Metric.closedBall (0 : ℂ) (Real.exp c) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (n : ℤ) :
    let hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
      (Metric.closedBall_subset_closedBall
        (Real.exp_le_exp.mpr hbc.le)).trans hCj
    let f := complexFibreRealFourierSmoothScalar
      C σ hSmooth j b hBj Complex.reCLM n
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (a : ℝ) (hda : d < a) (hab : a < b),
      let hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
        (complexFibreLineFrameChart C σ hSmooth O j).target :=
        (Metric.closedBall_subset_closedBall
          (Real.exp_le_exp.mpr hab.le)).trans hBj
      ∃ g : G,
        g - complexFibreScalarEnergyGraphOfSmooth
          C σ hSmooth P A f ∈
            complexFibreScalarDirichletVariations
              C σ hSmooth P A j a ∧
        (∀ w : complexFibreScalarDirichletVariations
            C σ hSmooth P A j a,
          inner ℂ (D g) (D (w : G)) = 0) ∧
        (complexFibreIntegratedRealCircleTraceAt
          C σ hSmooth P A j a hAj g =
          (Real.exp (a - b) ^ n.natAbs : ℝ) •
            modePartH Complex.reCLM n) ∧
        (∀ k : ℤ, k ≠ n → k ≠ -n →
          coeff (complexFibreIntegratedRealCircleTraceAt
            C σ hSmooth P A j a hAj g) k = 0) ∧
        ‖complexFibreIntegratedRealCircleTraceAt
          C σ hSmooth P A j c hCj g‖ ≤ M := by
  exact exists_complexFibreFourierEuler_uniformOuter
    C σ hSmooth P A j d b c hdb hbc hCj Complex.reCLM n
    (fun k hk hkm =>
      realCosine_coeff_eq_zero_off_signed_modes n k hk hkm)

/-- The independent sine tests satisfy the same original geometric
uniform outer control with correct reality and negative-frequency signs. -/
theorem exists_complexFibreSineEuler_uniformOuter
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (d b c : ℝ) (hdb : d < b) (hbc : b < c)
    (hCj : Metric.closedBall (0 : ℂ) (Real.exp c) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (n : ℤ) :
    let hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
      (Metric.closedBall_subset_closedBall
        (Real.exp_le_exp.mpr hbc.le)).trans hCj
    let f := complexFibreRealFourierSmoothScalar
      C σ hSmooth j b hBj Complex.imCLM n
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (a : ℝ) (hda : d < a) (hab : a < b),
      let hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
        (complexFibreLineFrameChart C σ hSmooth O j).target :=
        (Metric.closedBall_subset_closedBall
          (Real.exp_le_exp.mpr hab.le)).trans hBj
      ∃ g : G,
        g - complexFibreScalarEnergyGraphOfSmooth
          C σ hSmooth P A f ∈
            complexFibreScalarDirichletVariations
              C σ hSmooth P A j a ∧
        (∀ w : complexFibreScalarDirichletVariations
            C σ hSmooth P A j a,
          inner ℂ (D g) (D (w : G)) = 0) ∧
        (complexFibreIntegratedRealCircleTraceAt
          C σ hSmooth P A j a hAj g =
          (Real.exp (a - b) ^ n.natAbs : ℝ) •
            modePartH Complex.imCLM n) ∧
        (∀ k : ℤ, k ≠ n → k ≠ -n →
          coeff (complexFibreIntegratedRealCircleTraceAt
            C σ hSmooth P A j a hAj g) k = 0) ∧
        ‖complexFibreIntegratedRealCircleTraceAt
          C σ hSmooth P A j c hCj g‖ ≤ M := by
  exact exists_complexFibreFourierEuler_uniformOuter
    C σ hSmooth P A j d b c hdb hbc hCj Complex.imCLM n
    (fun k hk hkm =>
      realSine_coeff_eq_zero_off_signed_modes n k hk hkm)

end ArithCoh.Archimedean
end
