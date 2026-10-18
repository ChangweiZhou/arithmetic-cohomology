module

public import RequestProject.Archimedean.WentworthFourierMinimizerUniformOuter
public import RequestProject.Archimedean.WentworthEulerExteriorThreeCircleTail
public import RequestProject.Archimedean.WentworthDirichletEulerEnergyBound

set_option autoImplicit false

/-!
# ONE original Fourier Euler family, with moving smooth exterior cutoffs

This is the geometrically important combination of the preceding
independent original-surface producers:

* global smooth unweighted Fourier coordinate datum;
* original area-L² disk-constrained Dirichlet Euler minimizer;
* exact completed inner real trace with finite signed Fourier support;
* one common L² norm bound on a FIXED outer physical circle c;
* ANY intermediate harmonic cutoff a<r<s<b, with an actual globally
  smooth exterior F_(a,r,s) matching the SAME Euler minimizer g_a at
  ALL THREE circles s, b, c;
* a simultaneous finite-set Parseval bound on ALL unwanted modes at s,
  with right side (2/pi)(s-a) times the norm squared of the ORIGINAL
  FIXED smooth input's dbar derivative, NOT the chosen minimizer.

The minimizer g_a can be held fixed as r,s vary, because the Euler
solution itself is chosen before these two moving harmonic radii.
Only its smooth cutoff representative depends on the auxiliary radii.
This allows the inner offset s-a to vanish much faster than b-a
without changing the original data or losing the fixed outer bound.

The remaining H¹ core step must propagate this small high-frequency
tail to the target b using the already proved three-circle H² estimate,
choose the rates, sum both Fourier signs, and use signed Fourier
H²→H¹ interpolation. No geometric graph equality is declared here.

No Lean/lake compilation or recursive axiom audit was run.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace ArithCoh.Archimedean

open WentworthCircle WentworthCollar

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

local instance fourierUniformTailTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H

local instance fourierUniformTailNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- ACTUAL Fourier Euler minimizers with the same constant M for
all constrained disk radii a and with a UNIFORMLY bounded
high-Fourier-tail energy independent of how the harmonic smooth
cutoff r,s is later chosen.

This statement uses only original constructed geometry and true
Haar-L² Parseval. It is stronger than asserting the existence of
an unrelated harmonic witness for each pair of radii. -/
theorem exists_complexFibreFourierEuler_uniform_outer_and_tail_family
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
        (g - complexFibreScalarEnergyGraphOfSmooth
            C σ hSmooth P A f ∈
            complexFibreScalarDirichletVariations
              C σ hSmooth P A j a) ∧
        (∀ w : complexFibreScalarDirichletVariations
            C σ hSmooth P A j a,
          inner ℂ (D g) (D (w : G)) = 0) ∧
        (complexFibreIntegratedRealCircleTraceAt
          C σ hSmooth P A j a hAj g =
            (Real.exp (a - b) ^ n.natAbs : ℝ) • modePartH L n) ∧
        (∀ k : ℤ, k ≠ n → k ≠ -n →
          coeff (complexFibreIntegratedRealCircleTraceAt
            C σ hSmooth P A j a hAj g) k = 0) ∧
        (‖complexFibreIntegratedRealCircleTraceAt
          C σ hSmooth P A j c hCj g‖ ≤ M) ∧
        ∀ (r s : ℝ) (har : a < r) (hrs : r < s)
          (hsb : s < b),
          let hSj : Metric.closedBall (0 : ℂ) (Real.exp s) ⊆
            (complexFibreLineFrameChart C σ hSmooth O j).target :=
            (Metric.closedBall_subset_closedBall
              (Real.exp_le_exp.mpr (hsb.trans hbc).le)).trans hCj
          ∃ F : complexFibreSmoothScalarSubmodule C σ hSmooth,
            (complexFibreSmoothScalarRealPart C σ hSmooth F ∈
               complexFibreRealHarmonicExteriorSpace
                 C σ hSmooth P A j r) ∧
            (complexFibreSmoothScalarRealCircleTraceAt
               C σ hSmooth j s hSj F =
             complexFibreIntegratedRealCircleTraceAt
               C σ hSmooth P A j s hSj g) ∧
            (complexFibreSmoothScalarRealCircleTraceAt
               C σ hSmooth j b hBj F =
             complexFibreIntegratedRealCircleTraceAt
               C σ hSmooth P A j b hBj g) ∧
            (complexFibreSmoothScalarRealCircleTraceAt
               C σ hSmooth j c hCj F =
             complexFibreIntegratedRealCircleTraceAt
               C σ hSmooth P A j c hCj g) ∧
            (‖complexFibreSmoothScalarRealCircleTraceAt
               C σ hSmooth j c hCj F‖ ≤ M) ∧
            ∀ (B : Finset ℤ), (∀ k ∈ B, k ≠ n ∧ k ≠ -n) →
              (∑ k ∈ B, ‖coeff
                (complexFibreSmoothScalarRealCircleTraceAt
                  C σ hSmooth j s hSj F) k‖ ^ 2) ≤
              (2 * Real.pi)⁻¹ *
                ((s - a) * (4 * ‖D
                  (complexFibreScalarEnergyGraphOfSmooth
                    C σ hSmooth P A f)‖ ^ 2)) := by
  dsimp only
  let hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
    (Metric.closedBall_subset_closedBall
      (Real.exp_le_exp.mpr hbc.le)).trans hCj
  let f := complexFibreRealFourierSmoothScalar
      C σ hSmooth j b hBj L n
  let fG : G := complexFibreScalarEnergyGraphOfSmooth
      C σ hSmooth P A f
  obtain ⟨M, hM, hAll⟩ :=
    exists_complexFibreFourierEuler_uniformOuter
      C σ hSmooth P A j d b c hdb hbc hCj L n hSupport
  refine ⟨M, hM, ?_⟩
  intro a hda hab
  obtain ⟨g, hVar, hEuler, hMode, hTail, hOuter⟩ :=
    hAll a hda hab
  refine ⟨g, hVar, hEuler, hMode, hTail, hOuter, ?_⟩
  intro r s har hrs hsb
  let hSj : Metric.closedBall (0 : ℂ) (Real.exp s) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
    (Metric.closedBall_subset_closedBall
      (Real.exp_le_exp.mpr (hsb.trans hbc).le)).trans hCj
  have hTailS :
      let hSj' : Metric.closedBall (0 : ℂ) (Real.exp s) ⊆
        (complexFibreLineFrameChart C σ hSmooth O j).target :=
        (Metric.closedBall_subset_closedBall
          (Real.exp_le_exp.mpr (hsb.trans hbc).le)).trans hCj
      let hAj' : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
        (complexFibreLineFrameChart C σ hSmooth O j).target :=
        (Metric.closedBall_subset_closedBall
          (Real.exp_le_exp.mpr (har.trans hrs).le)).trans hSj'
      ∀ k : ℤ, k ≠ n → k ≠ -n →
        coeff (complexFibreIntegratedRealCircleTraceAt
          C σ hSmooth P A j a hAj' g) k = 0 := by
    dsimp only
    intro k hk hkm
    exact hTail k hk hkm
  obtain ⟨F, hHarm, hSameS, hSameB, hSameC, hParseval⟩ :=
    exists_complexFibreEuler_exterior_threeCircle_tail_finset_sq_le
      C σ hSmooth P A j a r s b c har hrs
      hsb hbc hCj g hEuler n hTailS
  have hDer : ‖D g‖ ≤ ‖D fG‖ :=
    complexFibreScalarDirichletEuler_derivative_norm_le
      C σ hSmooth P A j a fG g hVar hEuler
  have hDerSq : ‖D g‖ ^ 2 ≤ ‖D fG‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hDer
  have hFactor : 0 ≤ (2 * Real.pi)⁻¹ * ((s - a) * 4) := by
    positivity
  refine ⟨F, hHarm, hSameS, hSameB, hSameC, ?_, ?_⟩
  · rw [hSameC]
    exact hOuter
  · intro B hOff
    calc
      (∑ k ∈ B, ‖coeff
        (complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j s hSj F) k‖ ^ 2) ≤
        (2 * Real.pi)⁻¹ * ((s - a) * (4 * ‖D g‖ ^ 2)) :=
          hParseval B hOff
      _ = ((2 * Real.pi)⁻¹ * ((s - a) * 4)) * ‖D g‖ ^ 2 := by ring
      _ ≤ ((2 * Real.pi)⁻¹ * ((s - a) * 4)) * ‖D fG‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hDerSq hFactor
      _ = (2 * Real.pi)⁻¹ * ((s - a) * (4 * ‖D fG‖ ^ 2)) := by ring

end ArithCoh.Archimedean
end
