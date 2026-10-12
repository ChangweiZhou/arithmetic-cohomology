module

public import RequestProject.Archimedean.WentworthEulerSmoothExteriorTwoCircles
public import RequestProject.Archimedean.ComplexFibreCompletedRadialDerivativeEnergy
public import RequestProject.Archimedean.WentworthRealFourierHaarTests
public import Mathlib.Analysis.Normed.Lp.lpSpace

set_option autoImplicit false

/-!
# Uniform Parseval control of EVERY unwanted original exterior Fourier mode

The original Euler constrained solution g is not assumed smooth at
its disk boundary a. But it has:
* an ACTUAL completed real-Haar trace at a;
* an original real-smooth harmonic cutoff representative F on
  every strictly smaller exterior r>a;
* a literal equality of F's two outer real circle traces with the
  completed traces of that SAME g.

If the completed inner trace has only the two signed frequencies
{n,-n}, ALL other coefficients of F on a nearby physical circle
s can be controlled in ℓ² simultaneously:

  sum_{k in B} |(F|_{C_s})_k|²
    <= (2/pi)(s-a) ‖dbar g‖²,

for every finite B disjoint from {n,-n}. The bound follows from
the original two-radius completed trace energy AND the actual
signed Haar Fourier isometry, not from isolated per-mode estimates.

The finite-set formulation is exactly what is required for an
ℓ²-tail norm bound via Mathlib's norm characterization, without
a new custom projection or a fabricated real Fourier Hilbert basis.

This does NOT yet prove the uniform H² normal trace on the target
circle, geometric essential self-adjointness or bosonization.

Source-only; no Lean compilation or kernel audit.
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

local instance fourierTailParsevalTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H

local instance fourierTailParsevalNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- Original harmonic Euler representative with a SINGLE uniform
finite-set bound on all unwanted true signed Haar Fourier modes.
The inner radius a is the genuine constrained disk and the
smooth exterior threshold r is strictly larger than a. -/
theorem exists_complexFibreEuler_exterior_FourierTail_finset_sq_le
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a r s c : ℝ) (har : a < r) (hrs : r < s) (hsc : s < c)
    (hCj : Metric.closedBall (0 : ℂ) (Real.exp c) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (g : G)
    (hEuler : ∀ w : complexFibreScalarDirichletVariations
      C σ hSmooth P A j a,
      inner ℂ (D g) (D (w : G)) = 0)
    (n : ℤ)
    (hTail :
      let hSj : Metric.closedBall (0 : ℂ) (Real.exp s) ⊆
        (complexFibreLineFrameChart C σ hSmooth O j).target :=
        (Metric.closedBall_subset_closedBall
          (Real.exp_le_exp.mpr hsc.le)).trans hCj
      let hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
        (complexFibreLineFrameChart C σ hSmooth O j).target :=
        (Metric.closedBall_subset_closedBall
          (Real.exp_le_exp.mpr (har.trans hrs).le)).trans hSj
      ∀ (k : ℤ), k ≠ n → k ≠ -n →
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
      ∀ (B : Finset ℤ), (∀ k ∈ B, k ≠ n ∧ k ≠ -n) →
        (∑ k ∈ B, ‖coeff
          (complexFibreSmoothScalarRealCircleTraceAt
            C σ hSmooth j s hSj F) k‖ ^ 2) ≤
          (2 * Real.pi)⁻¹ * ((s - a) * (4 * ‖D g‖ ^ 2)) := by
  dsimp only at hTail ⊢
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
  obtain ⟨F, hHarm, hEqS, hEqC⟩ :=
    exists_complexFibreEuler_smoothExterior_twoRealCircleTraces
      C σ hSmooth P A j a r s c har hrs hsc hCj g hEuler
  have hEnergy :
      ‖Ts g - Ta g‖ ^ 2 ≤
        (2 * Real.pi)⁻¹ * ((s - a) * (4 * ‖D g‖ ^ 2)) :=
    complexFibreIntegratedRealCircleTrace_sub_derivative_sq_le
      C σ hSmooth P A j a s (har.trans hrs) hSj g
  refine ⟨F, hHarm, hEqS, hEqC, ?_⟩
  intro B hOff
  have hCoeff (k : ℤ) (hk : k ∈ B) :
      coeff (Fs F) k = coeff (Ts g - Ta g) k := by
    obtain ⟨hkn, hkm⟩ := hOff k hk
    rw [hEqS, coeff_sub_genuine, hTail k hkn hkm, sub_zero]
  have hSum :
      (∑ k ∈ B, ‖coeff (Fs F) k‖ ^ 2) =
      (∑ k ∈ B, ‖coeff (Ts g - Ta g) k‖ ^ 2) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hCoeff k hk]
  have hParseval :
      (∑ k ∈ B, ‖coeff (Ts g - Ta g) k‖ ^ 2) ≤
      ‖Ts g - Ta g‖ ^ 2 := by
    have h := lp.sum_rpow_le_norm_rpow
      (by norm_num : 0 < (2 : ENNReal).toReal)
      (transform (Ts g - Ta g)) B
    simpa only [coeff,
      show (2 : ENNReal).toReal = 2 by norm_num,
      transform.norm_map] using h
  rw [hSum]
  exact hParseval.trans hEnergy

end ArithCoh.Archimedean
end
