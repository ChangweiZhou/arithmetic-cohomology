module

public import RequestProject.Archimedean.WentworthFourierEulerQuarticUniformH2
public import RequestProject.Archimedean.WentworthSignedHaarH2H1Quantitative

set_option autoImplicit false

/-!
# ACTUAL original smooth harmonic exterior Fourier H¹ approximation

For every fixed signed Fourier mode n and REAL component L (cosine
or sine), the original compact complex-fibre quartic Dirichlet
Euler construction produces actual globally smooth scalar exteriors
F_a that are harmonic outside a genuine smaller disk, with:

 (1) a target value trace Tr_b(F_a) approximating the TRUE Haar real
     mode in squared L² error O(δ), δ=b-a;
 (2) a UNIFORM second Fourier derivative bound at target b.

This file derives the quantitative joint original Haar Fourier
graph estimates:

 ||Tr_b(F_a)-v_n||² ≤ C_n δ,
 || |D|Tr_b(F_a)-|D|v_n||²
    ≤ sqrt(C_n δ) (sqrt(M₂) + || |D|²v_n||),

where v_n is the actual real cosine/sine Haar mode, NOT an
abstract real Fourier model. All modes ±n and n=0 are retained.

The original geometric exterior normal is related on smooth
exteriors by the independently constructed, intrinsically bounded
Q_geom = Λ_ext - |D|. This file does NOT silently equate their
domains; graph closure is the next separate genuine geometric step.

Source-only proof; no Lean/lake compilation or audit run.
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

local instance quarticEulerH1Topology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- Quantitative **joint** Fourier-H¹ approximation on the ORIGINAL
smooth harmonic exterior domain. Both approximation errors are
computed in the same genuine two-sided probability-Haar circle space
and arise from the SAME original globally smooth scalar F_a. -/
theorem exists_complexFibreFourierEuler_quartic_H1_approx
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (d b c : ℝ) (hdb : d < b) (hbc : b < c)
    (hCj : Metric.closedBall (0 : ℂ) (Real.exp c) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (L : ℂ →L[ℝ] ℝ) (n : ℤ)
    (hSupport : ∀ k : ℤ, k ≠ n → k ≠ -n →
      coeff (modePartH L n) k = 0)
    (hModeDom : modePartH L n ∈ absDDomain)
    (hModeEigen :
      absD ⟨modePartH L n, hModeDom⟩ =
        (frequency n : ℂ) • modePartH L n) :
    let hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
      (Metric.closedBall_subset_closedBall
        (Real.exp_le_exp.mpr hbc.le)).trans hCj
    let f := complexFibreRealFourierSmoothScalar
      C σ hSmooth j b hBj L n
    let fG := complexFibreScalarEnergyGraphOfSmooth
      C σ hSmooth P A f
    let hMode2 : absD ⟨modePartH L n, hModeDom⟩ ∈ absDDomain :=
      absD_real_eigenmode_second_mem
        (modePartH L n) hModeDom (frequency n) hModeEigen
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧
      ∀ (a : ℝ) (hda : d < a) (hab : a < b)
        (hHalf : b - a ≤ 1 / 2),
      let r : ℝ := a + (b - a) ^ 4 / 2
      let E : ℝ :=
        (2 * Real.pi)⁻¹ *
          ((b - a) * (16 * ‖complexFibreIntegratedGlobalGraphDerivative
            C σ hSmooth O P A
              (complexFibreCanonicalUnitMetric C σ hSmooth)
            fG‖ ^ 2))
      ∃ F : complexFibreSmoothScalarSubmodule C σ hSmooth,
        (complexFibreSmoothScalarRealPart C σ hSmooth F ∈
          complexFibreRealHarmonicExteriorSpace
            C σ hSmooth P A j r) ∧
        (∃ hv : complexFibreSmoothScalarRealCircleTraceAt
            C σ hSmooth j b hBj F ∈ absDDomain,
          ‖complexFibreSmoothScalarRealCircleTraceAt
            C σ hSmooth j b hBj F - modePartH L n‖ ^ 2 ≤ E ∧
          ‖absD ⟨complexFibreSmoothScalarRealCircleTraceAt
            C σ hSmooth j b hBj F, hv⟩ -
              absD ⟨modePartH L n, hModeDom⟩‖ ^ 2 ≤
            Real.sqrt E * (Real.sqrt M₂ +
              ‖absD ⟨absD ⟨modePartH L n, hModeDom⟩, hMode2⟩‖)) := by
  dsimp only
  let hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
    (Metric.closedBall_subset_closedBall
      (Real.exp_le_exp.mpr hbc.le)).trans hCj
  let f := complexFibreRealFourierSmoothScalar
    C σ hSmooth j b hBj L n
  let fG := complexFibreScalarEnergyGraphOfSmooth
    C σ hSmooth P A f
  let hMode2 : absD ⟨modePartH L n, hModeDom⟩ ∈ absDDomain :=
    absD_real_eigenmode_second_mem
      (modePartH L n) hModeDom (frequency n) hModeEigen
  obtain ⟨M₂, hM₂, hFamily⟩ :=
    exists_complexFibreFourierEuler_quartic_uniformH2
      C σ hSmooth P A j d b c hdb hbc hCj L n hSupport
  refine ⟨M₂, hM₂, ?_⟩
  intro a hda hab hHalf
  obtain ⟨F, hHarm, ⟨hv, hv2, hH2⟩, hL2⟩ :=
    hFamily a hda hab hHalf
  let E : ℝ := (2 * Real.pi)⁻¹ *
    ((b - a) * (16 *
      ‖complexFibreIntegratedGlobalGraphDerivative
        C σ hSmooth O P A (complexFibreCanonicalUnitMetric C σ hSmooth)
          fG‖ ^ 2))
  have hE : 0 ≤ E := by dsimp [E]; positivity
  let v : absDDomain :=
    ⟨complexFibreSmoothScalarRealCircleTraceAt
       C σ hSmooth j b hBj F, hv⟩
  let m : absDDomain :=
    ⟨modePartH L n, hModeDom⟩
  have hInterp :=
    absD_difference_norm_sq_le_of_H2_and_L2_sq
      v m hv2 hMode2 M₂ E hM₂ hE hH2 hL2
  refine ⟨F, hHarm, hv, hL2, ?_⟩
  exact hInterp

end ArithCoh.Archimedean
end
