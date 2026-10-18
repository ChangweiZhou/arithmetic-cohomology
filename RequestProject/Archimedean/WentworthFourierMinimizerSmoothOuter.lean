module

public import RequestProject.Archimedean.WentworthFourierMinimizerUniformOuter
public import RequestProject.Archimedean.WentworthEulerSmoothExteriorFixedOuter

set_option autoImplicit false

/-!
# Same Fourier Euler minimizer: exact inner modes AND smooth outer geometry

For the ORIGINAL globally smooth real cosine/sine Fourier prescription,
a family of actual disk-constrained Euler minimizers is constructed on
increasing inner radii a→b, with:

* their genuine completed inner trace exactly a scalar multiple of one
  real signed Fourier mode, supported in {n,-n};
* the Euler equation for the ORIGINAL global completed dbar energy;
* one fixed outer circle c>b and a common L² bound, independent of a;
* for the SAME minimizer g_a, an ORIGINAL globally smooth scalar F_a,
  real-harmonic on the exterior of r=(a+b)/2 and with L² trace
  on circle c exactly equal to the completed trace of g_a.

This eliminates the mismatch of unrelated Euler witnesses and the
mismatch between the completed outer data and original smooth exterior
geometry. The smooth representative is not asserted harmonic at the
inner boundary a. That remaining limiting trace/normal theorem is
essential for the original geometric H¹ core.

Source-only proof; no Lean/lake compilation or recursive axiom audit.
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

local instance fourierSmoothOuterTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H

local instance fourierSmoothOuterNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- ORIGINAL Fourier boundary input realized by the SAME actual
minimizer whose completed outer trace is a uniformly bounded
smooth harmonic exterior scalar at one FIXED outer circle.

The only assumed Fourier condition is the elementary explicit
support of the chosen real cosine/sine circle mode. It is proved
for the two required components in WentworthOriginalFourierModeSupport. -/
theorem exists_complexFibreFourierEuler_smoothExterior_uniformOuter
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
      let r : ℝ := (a + b) / 2
      ∃ (g : G) (F : complexFibreSmoothScalarSubmodule C σ hSmooth),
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
        (complexFibreSmoothScalarRealPart C σ hSmooth F ∈
          complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j r) ∧
        (complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j c hCj F =
          complexFibreIntegratedRealCircleTraceAt
            C σ hSmooth P A j c hCj g) ∧
        ‖complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j c hCj F‖ ≤ M := by
  dsimp only
  let hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
    (Metric.closedBall_subset_closedBall
      (Real.exp_le_exp.mpr hbc.le)).trans hCj
  let f := complexFibreRealFourierSmoothScalar
    C σ hSmooth j b hBj L n
  obtain ⟨M, hM, hAll⟩ :=
    exists_complexFibreFourierEuler_uniformOuter
      C σ hSmooth P A j d b c hdb hbc hCj L n hSupport
  refine ⟨M, hM, ?_⟩
  intro a hda hab
  obtain ⟨g, hVar, hEuler, hMode, hTail, hBound⟩ :=
    hAll a hda hab
  let r : ℝ := (a + b) / 2
  have har : a < r := by dsimp [r]; linarith
  have hrc : r < c := by dsimp [r]; linarith
  obtain ⟨F, hHarm, hTrace⟩ :=
    exists_complexFibreEuler_realSmoothExterior_fixedOuterTrace
      C σ hSmooth P A j a r c har hrc hCj g hEuler
  refine ⟨g, F, hVar, hEuler, hMode, hTail, hHarm, hTrace, ?_⟩
  rw [hTrace]
  exact hBound

end ArithCoh.Archimedean
end
