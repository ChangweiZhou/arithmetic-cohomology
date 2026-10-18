module

public import RequestProject.Archimedean.WentworthOriginalExteriorH2FromTail
public import RequestProject.Archimedean.WentworthFourierEulerUniformTailFamily
public import RequestProject.Archimedean.WentworthDirichletEveryEulerTargetApprox
public import RequestProject.Archimedean.WentworthQuarticCollarRadius

set_option autoImplicit false

/-!
# ORIGINAL Wentworth Fourier Euler family: UNIFORM genuine H² and L² convergence

This is the first full-family quantitative synthesis of:
  * true original globally smooth real cosine/sine Fourier data;
  * the disk-constrained original Euler energy minimizer;
  * the *same* minimizer's exact finite signed inner Fourier support;
  * its uniform target and fixed-outer circle real L² traces;
  * a single original smooth real harmonic exterior F at all circles;
  * the simultaneous Parseval tail off {n,-n};
  * original three-circle harmonic Fourier coefficients;
  * the signed-Haar weighted ℓ²/H² construction;
  * the quartic shrinking-radius estimate.

Fix d<b<c in an original chart and a signed Fourier component n.
For a→b with b-a≤1/2 choose
  r=a+(b-a)^4/2,   s=a+(b-a)^4.
The same global smooth real harmonic exterior F_a is harmonic
outside r, and its true target boundary trace satisfies

  sup_a || |D|² Tr_b F_a ||² <= M₂ < infinity,

where M₂ is independent of a. Moreover the SAME F_a satisfies
  ||Tr_b F_a - Re/Im(e^{inθ})||²
    <= (2π)^(-1) 16(b-a) ||D f_n||².

The original weighted Fourier graph H¹ convergence is a downstream
interpolation step. No essential self-adjointness or bosonization
determinant is claimed here.

Source-only candidate; no Lean/lake compilation or axiom audit.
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

local instance quarticEulerH2Topology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H

local instance quarticEulerH2Normed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- Actual original smooth harmonic exterior approximations to a fixed
real Fourier boundary component, with UNIFORM H² Fourier norm.
The approximants' squared L² error has explicit O(b-a) scale.

The same F_a supplies the exterior harmonicity, target L² error,
H² membership and H² norm. No distinct Poisson/Dirichlet witness
is swapped into the proof. -/
theorem exists_complexFibreFourierEuler_quartic_uniformH2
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
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧
      ∀ (a : ℝ) (hda : d < a) (hab : a < b)
        (hHalf : b - a ≤ 1 / 2),
      let r : ℝ := a + (b - a) ^ 4 / 2
      ∃ F : complexFibreSmoothScalarSubmodule C σ hSmooth,
        (complexFibreSmoothScalarRealPart C σ hSmooth F ∈
          complexFibreRealHarmonicExteriorSpace
            C σ hSmooth P A j r) ∧
        (∃ hv : complexFibreSmoothScalarRealCircleTraceAt
            C σ hSmooth j b hBj F ∈ absDDomain,
          ∃ hv2 : absD ⟨complexFibreSmoothScalarRealCircleTraceAt
              C σ hSmooth j b hBj F, hv⟩ ∈ absDDomain,
            ‖absD ⟨absD ⟨complexFibreSmoothScalarRealCircleTraceAt
              C σ hSmooth j b hBj F, hv⟩, hv2⟩‖ ^ 2 ≤ M₂) ∧
        ‖complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j b hBj F - modePartH L n‖ ^ 2 ≤
          (2 * Real.pi)⁻¹ *
            ((b - a) * (16 * ‖D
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
  obtain ⟨Mc, hMc, hAll⟩ :=
    exists_complexFibreFourierEuler_uniform_outer_and_tail_family
      C σ hSmooth P A j d b c hdb hbc hCj L n hSupport
  obtain ⟨Mb, hMb, hBoundB⟩ :=
    exists_complexFibreDirichlet_uniform_outer_bound_for_every_Euler
      C σ hSmooth P A j d b hdb hBj f
  let K₀ : ℝ := (2 * Real.pi)⁻¹ * (4 * ‖D fG‖ ^ 2)
  let β : ℝ := 4 / (c - b) ^ 2
  let M₂ : ℝ :=
    2 * frequency n ^ 4 * Mb ^ 2 +
      2 * (256 * K₀ + β ^ 2 * Mc ^ 2)
  have hK : 0 ≤ K₀ := by dsimp [K₀]; positivity
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hM₂ : 0 ≤ M₂ := by
    dsimp [M₂]
    positivity
  refine ⟨M₂, hM₂, ?_⟩
  intro a hda hab hHalf
  let δ : ℝ := b - a
  let r : ℝ := a + δ ^ 4 / 2
  let s : ℝ := a + δ ^ 4
  obtain ⟨har, hrs, hsb⟩ :=
    quartic_collars_nested a b hab hHalf
  have hr : a < r := har
  have hrs' : r < s := hrs
  have hs : s < b := hsb
  obtain ⟨g, hVar, hEuler, _hMode, _hTail, hOuter, hSmooth⟩ :=
    hAll a hda hab
  obtain ⟨F, hHarm, hSameS, hSameB, hSameC,
      hOuterSmooth, hTailF⟩ :=
    hSmooth r s hr hrs' hs
  let hSj : Metric.closedBall (0 : ℂ) (Real.exp s) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
    (Metric.closedBall_subset_closedBall
      (Real.exp_le_exp.mpr (hs.trans hbc).le)).trans hCj
  let ε : ℝ := (2 * Real.pi)⁻¹ *
    ((s - a) * (4 * ‖D fG‖ ^ 2))
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hTail :
      ∀ (B : Finset ℤ), (∀ k ∈ B, k ≠ n ∧ k ≠ -n) →
        (∑ k ∈ B, ‖coeff
          (complexFibreSmoothScalarRealCircleTraceAt
            C σ hSmooth j s hSj F) k‖ ^ 2) ≤ ε := by
    intro B hOff
    exact hTailF B hOff
  obtain ⟨hv, hv2, hH2⟩ :=
    complexFibreOriginalHarmonicExterior_trace_H2_of_tail
      C σ hSmooth P A j r s b c hrs' hs hbc hCj
      F hHarm n ε hε hTail
  have hBnorm :
      ‖complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j b hBj F‖ ≤ Mb := by
    rw [hSameB]
    exact hBoundB a hda hab g hVar hEuler
  have hBsq :
      ‖complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j b hBj F‖ ^ 2 ≤ Mb ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hMb).mpr hBnorm
  have hCsq :
      ‖complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j c hCj F‖ ^ 2 ≤ Mc ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hMc).mpr hOuterSmooth
  have hεEq : ε = (s - a) * K₀ := by
    dsimp [ε, K₀]
    ring
  have hTailBound :
      (4 / (b - s) ^ 2) ^ 2 * ε ≤ 256 * K₀ := by
    rw [hεEq]
    change (4 / (b - (a + (b - a) ^ 4)) ^ 2) ^ 2 *
      ((a + (b - a) ^ 4 - a) * K₀) ≤ 256 * K₀
    exact quartic_collars_second_derivative_tail_le
      a b K₀ hab hHalf hK
  have hUniform :
      2 * frequency n ^ 4 *
        ‖complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j b hBj F‖ ^ 2 +
      2 * (((4 / (b - s) ^ 2) ^ 2) * ε +
        ((4 / (c - b) ^ 2) ^ 2) *
          ‖complexFibreSmoothScalarRealCircleTraceAt
            C σ hSmooth j c hCj F‖ ^ 2) ≤ M₂ := by
    have hFirst :
        2 * frequency n ^ 4 *
          ‖complexFibreSmoothScalarRealCircleTraceAt
            C σ hSmooth j b hBj F‖ ^ 2 ≤
        2 * frequency n ^ 4 * Mb ^ 2 :=
      mul_le_mul_of_nonneg_left hBsq
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
          (pow_nonneg (frequency_nonneg n) 4))
    have hSecond :
        ((4 / (b - s) ^ 2) ^ 2) * ε +
          ((4 / (c - b) ^ 2) ^ 2) *
            ‖complexFibreSmoothScalarRealCircleTraceAt
              C σ hSmooth j c hCj F‖ ^ 2 ≤
        256 * K₀ + β ^ 2 * Mc ^ 2 := by
      exact add_le_add hTailBound
        (mul_le_mul_of_nonneg_left hCsq (sq_nonneg β))
    calc
      _ ≤ 2 * frequency n ^ 4 * Mb ^ 2 +
          2 * (256 * K₀ + β ^ 2 * Mc ^ 2) :=
        add_le_add hFirst
          (mul_le_mul_of_nonneg_left hSecond
            (by norm_num : (0 : ℝ) ≤ 2))
      _ = M₂ := rfl
  have hInput :
      complexFibreIntegratedRealCircleTraceAt
        C σ hSmooth P A j b hBj fG = modePartH L n := by
    calc
      _ = complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j b hBj f :=
        complexFibreIntegratedRealCircleTraceAt_ofSmooth
          C σ hSmooth P A j b hBj f
      _ = modePartH L n :=
        complexFibreRealFourierSmoothScalar_realCircleTrace_eq
          C σ hSmooth j b hBj L n
  have hError := complexFibreDirichletEveryEuler_targetRealTrace_error_sq_le
    C σ hSmooth P A j a b hab hBj fG g hVar hEuler
  rw [← hSameB, hInput] at hError
  refine ⟨F, hHarm, ⟨hv, hv2, hH2.trans hUniform⟩, ?_⟩
  exact hError

end ArithCoh.Archimedean
end
