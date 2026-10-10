module

public import RequestProject.Archimedean.ComplexFibreIntegratedResolventHilbertBasis
public import RequestProject.Archimedean.HilbertBasisHeatContinuity
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-! New reconstruction, 2026-10-09; requires fresh Lean validation.

The actual degree-zero heat family on the original integrated line Hilbert
space. The basis and nonnegative eigenvalues come from the published weak
resolvent. The multiplier, contraction, semigroup law, and strong initial
value are produced by the diagonal calculus, with no heat-family hypothesis.
The real-time wrapper uses `Real.toNNReal`; all semigroup statements use
nonnegative times. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace NNReal

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance reconstructedHeatPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "E" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "I" => ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A H
local notation "B" => complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P A H
local notation "eigenvalue" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H
local notation "hEigenvalue" => complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg C σ hSmooth L P A H

def complexFibreIntegratedHeatNNReal (t : ℝ≥0) : E →L[ℂ] E :=
  hilbertBasisDiagonalHeat B eigenvalue hEigenvalue t

def complexFibreIntegratedHeatReal (t : ℝ) : E →L[ℂ] E :=
  complexFibreIntegratedHeatNNReal C σ hSmooth L P A H (Real.toNNReal t)

theorem complexFibreIntegratedHeatReal_repr {t : ℝ} (ht : 0 ≤ t) (f : E) (i : I) :
    (B).repr (complexFibreIntegratedHeatReal C σ hSmooth L P A H t f) i =
      (Real.exp (-t * eigenvalue i) : ℂ) * (B).repr f i := by
  simpa only [complexFibreIntegratedHeatReal, complexFibreIntegratedHeatNNReal,
    Real.coe_toNNReal t ht] using hilbertBasisDiagonalHeat_repr B eigenvalue hEigenvalue (Real.toNNReal t) f i

theorem complexFibreIntegratedHeatReal_norm_apply_le (t : ℝ) (f : E) :
    ‖complexFibreIntegratedHeatReal C σ hSmooth L P A H t f‖ ≤ ‖f‖ :=
  hilbertBasisDiagonalHeat_norm_apply_le B eigenvalue hEigenvalue (Real.toNNReal t) f

theorem complexFibreIntegratedHeatReal_norm_le (t : ℝ) :
    ‖complexFibreIntegratedHeatReal C σ hSmooth L P A H t‖ ≤ 1 :=
  hilbertBasisDiagonalHeat_norm_le B eigenvalue hEigenvalue (Real.toNNReal t)

@[simp] theorem complexFibreIntegratedHeatReal_zero :
    complexFibreIntegratedHeatReal C σ hSmooth L P A H 0 = ContinuousLinearMap.id ℂ E := by
  simp only [complexFibreIntegratedHeatReal, Real.toNNReal_zero,
    complexFibreIntegratedHeatNNReal, hilbertBasisDiagonalHeat_zero]

theorem complexFibreIntegratedHeatReal_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    complexFibreIntegratedHeatReal C σ hSmooth L P A H (s + t) =
      (complexFibreIntegratedHeatReal C σ hSmooth L P A H s).comp
        (complexFibreIntegratedHeatReal C σ hSmooth L P A H t) := by
  simp only [complexFibreIntegratedHeatReal, Real.toNNReal_add hs ht,
    complexFibreIntegratedHeatNNReal, hilbertBasisDiagonalHeat_add]

theorem complexFibreIntegratedHeatReal_continuous (f : E) :
    Continuous (fun t : ℝ => complexFibreIntegratedHeatReal C σ hSmooth L P A H t f) :=
  (hilbertBasisDiagonalHeat_continuous B eigenvalue hEigenvalue f).comp continuous_real_toNNReal

theorem complexFibreIntegratedHeatReal_initial (f : E) :
    Filter.Tendsto (fun t : ℝ => complexFibreIntegratedHeatReal C σ hSmooth L P A H t f)
      (𝓝 0) (𝓝 f) := by
  simpa only [complexFibreIntegratedHeatReal_zero, ContinuousLinearMap.id_apply] using
    (complexFibreIntegratedHeatReal_continuous C σ hSmooth L P A H f).tendsto 0

end ArithCoh.Archimedean
