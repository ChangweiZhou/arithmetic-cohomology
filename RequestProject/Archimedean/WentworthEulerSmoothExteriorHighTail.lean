module

public import RequestProject.Archimedean.WentworthEulerSmoothExteriorTwoCircles
public import RequestProject.Archimedean.ComplexFibreCompletedRadialDerivativeEnergy
public import RequestProject.Archimedean.WentworthRealFourierHaarTests
public import Mathlib.Analysis.Normed.Lp.lpSpace

set_option autoImplicit false

/-!
# Actual Euler exterior: quantitative unwanted signed Fourier tail

Fix the true original compact-surface disk constraint at log radius a,
and choose a<r<s<c. An arbitrary geometric Euler solution g has a
globally smooth harmonic exterior realization F on the exterior of r,
whose true geometric traces at BOTH s and c equal g's completed traces.

If the completed constrained boundary trace of g at a has ZERO
signed Fourier coefficient k, the genuine Haar coefficient of F
at s obeys the sharp radial graph derivative-seminorm inequality:

  |(F|_{C_s})_k|² <= (2/pi) (s-a) ‖dbar g‖².

This is proved using Mathlib's TRUE two-sided Haar Fourier isometry,
the previously constructed completed two-circle trace energy, and
the actual smooth-exterior locality/realization. It is not a
hypothesized harmonic lifting theorem. In particular the full
high-frequency tail can be controlled for the previously constructed
original cosine/sine minimizers whose coefficients vanish off {n,-n}.

The remaining geometric H¹ core proof must combine this with
three-circle H² smoothing at s<b<c and take r,s down toward a at
a rate fast enough relative to b-a. This file makes no such
unproved limiting or uniform graph-domain assertion.

Source-only; no Lean/lake compilation or kernel audit.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCircle

open scoped ENNReal

/-- Every coefficient of the actual signed Fourier Haar-L² Hilbert
basis is norm-controlled by the WHOLE original Haar-L² boundary
vector. This is the genuine Mathlib lp(ℤ,2) coordinate inequality,
not a separately stipulated Fourier coefficient bound. -/
theorem coeff_norm_le_real_Haar_norm (v : H) (k : ℤ) :
    ‖coeff v k‖ ≤ ‖v‖ := by
  calc
    ‖coeff v k‖ = ‖(transform v) k‖ := rfl
    _ ≤ ‖transform v‖ :=
      lp.norm_apply_le_norm
        (by norm_num : (2 : ENNReal) ≠ 0) (transform v) k
    _ = ‖v‖ := transform.norm_map v

end ArithCoh.Archimedean.WentworthCircle

namespace ArithCoh.Archimedean

open WentworthCircle WentworthCollar

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

local instance eulerSmoothExteriorTailTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H

local instance eulerSmoothExteriorTailNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- An original smooth harmonic exterior F of an ACTUAL completed
Euler solution has an arbitrarily small unwanted Fourier coefficient
at a nearby circle s, provided that coefficient vanishes at the
ORIGINAL constrained radius a. F is the SAME exterior at s and
at the fixed outer circle c.

No near-boundary normal trace or global smoothness of g is assumed. -/
theorem exists_complexFibreEuler_smoothExterior_unwantedCoeff_bound
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a r s c : ℝ) (har : a < r) (hrs : r < s) (hsc : s < c)
    (hCj : Metric.closedBall (0 : ℂ) (Real.exp c) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (g : G)
    (hEuler : ∀ w : complexFibreScalarDirichletVariations
        C σ hSmooth P A j a,
      inner ℂ (D g) (D (w : G)) = 0)
    (k : ℤ)
    (hZero :
      let hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
        (complexFibreLineFrameChart C σ hSmooth O j).target :=
        (Metric.closedBall_subset_closedBall
          (Real.exp_le_exp.mpr (har.trans hrs).le)).trans
          ((Metric.closedBall_subset_closedBall
            (Real.exp_le_exp.mpr hsc.le)).trans hCj)
      coeff (complexFibreIntegratedRealCircleTraceAt
        C σ hSmooth P A j a hAj g) k = 0) :
    let hSj : Metric.closedBall (0 : ℂ) (Real.exp s) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
      (Metric.closedBall_subset_closedBall
        (Real.exp_le_exp.mpr hsc.le)).trans hCj
    ∃ F : complexFibreSmoothScalarSubmodule C σ hSmooth,
      (complexFibreSmoothScalarRealPart C σ hSmooth F ∈
         complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j r) ∧
      (complexFibreSmoothScalarRealCircleTraceAt
         C σ hSmooth j s hSj F =
       complexFibreIntegratedRealCircleTraceAt
         C σ hSmooth P A j s hSj g) ∧
      (complexFibreSmoothScalarRealCircleTraceAt
         C σ hSmooth j c hCj F =
       complexFibreIntegratedRealCircleTraceAt
         C σ hSmooth P A j c hCj g) ∧
      ‖coeff (complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j s hSj F) k‖ ^ 2 ≤
        (2 * Real.pi)⁻¹ * ((s - a) * (4 * ‖D g‖ ^ 2)) := by
  dsimp only at hZero ⊢
  let hSj : Metric.closedBall (0 : ℂ) (Real.exp s) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
    (Metric.closedBall_subset_closedBall
      (Real.exp_le_exp.mpr hsc.le)).trans hCj
  let hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
    (Metric.closedBall_subset_closedBall
      (Real.exp_le_exp.mpr (har.trans hrs).le)).trans hSj
  let Ta := complexFibreIntegratedRealCircleTraceAt
      C σ hSmooth P A j a hAj
  let Ts := complexFibreIntegratedRealCircleTraceAt
      C σ hSmooth P A j s hSj
  let Fs := complexFibreSmoothScalarRealCircleTraceAt
      C σ hSmooth j s hSj
  obtain ⟨F, hHarm, hSameS, hSameC⟩ :=
    exists_complexFibreEuler_smoothExterior_twoRealCircleTraces
      C σ hSmooth P A j a r s c har hrs hsc hCj g hEuler
  have hCoeff :
      coeff (Fs F) k = coeff (Ts g - Ta g) k := by
    rw [hSameS, coeff_sub_genuine, hZero, sub_zero]
  have hNormCoeff :
      ‖coeff (Fs F) k‖ ≤ ‖Ts g - Ta g‖ := by
    rw [hCoeff]
    exact coeff_norm_le_real_Haar_norm _ _
  have hSq :
      ‖coeff (Fs F) k‖ ^ 2 ≤ ‖Ts g - Ta g‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hNormCoeff
  have hEnergy :
      ‖Ts g - Ta g‖ ^ 2 ≤
        (2 * Real.pi)⁻¹ * ((s - a) * (4 * ‖D g‖ ^ 2)) :=
    complexFibreIntegratedRealCircleTrace_sub_derivative_sq_le
      C σ hSmooth P A j a s (har.trans hrs) hSj g
  exact ⟨F, hHarm, hSameS, hSameC, hSq.trans hEnergy⟩

end ArithCoh.Archimedean
end
