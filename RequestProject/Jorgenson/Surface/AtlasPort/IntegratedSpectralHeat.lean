module

public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedResolventHilbertBasis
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

open CategoryTheory TopologicalSpace Set

open scoped Topology InnerProductSpace NNReal

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

local notation "E" => ComplexFibreLineL2 𝔛 P A H
local notation "I" => ComplexFibreIntegratedResolventBasisIndex 𝔛 P A H
local notation "B" => complexFibreIntegratedResolventHilbertBasis 𝔛 P A H
local notation "eigenvalue" => complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H
local notation "hEigenvalue" => complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg 𝔛 P A H

def complexFibreIntegratedHeatNNReal (t : ℝ≥0) : E →L[ℂ] E :=
  hilbertBasisDiagonalHeat B eigenvalue hEigenvalue t

def complexFibreIntegratedHeatReal (t : ℝ) : E →L[ℂ] E :=
  complexFibreIntegratedHeatNNReal 𝔛 P A H (Real.toNNReal t)

theorem complexFibreIntegratedHeatReal_repr {t : ℝ} (ht : 0 ≤ t) (f : E) (i : I) :
    (B).repr (complexFibreIntegratedHeatReal 𝔛 P A H t f) i =
      (Real.exp (-t * eigenvalue i) : ℂ) * (B).repr f i := by
  simpa only [complexFibreIntegratedHeatReal, complexFibreIntegratedHeatNNReal,
    Real.coe_toNNReal t ht] using hilbertBasisDiagonalHeat_repr B eigenvalue hEigenvalue (Real.toNNReal t) f i

theorem complexFibreIntegratedHeatReal_norm_apply_le (t : ℝ) (f : E) :
    ‖complexFibreIntegratedHeatReal 𝔛 P A H t f‖ ≤ ‖f‖ :=
  hilbertBasisDiagonalHeat_norm_apply_le B eigenvalue hEigenvalue (Real.toNNReal t) f

theorem complexFibreIntegratedHeatReal_norm_le (t : ℝ) :
    ‖complexFibreIntegratedHeatReal 𝔛 P A H t‖ ≤ 1 :=
  hilbertBasisDiagonalHeat_norm_le B eigenvalue hEigenvalue (Real.toNNReal t)

@[simp] theorem complexFibreIntegratedHeatReal_zero :
    complexFibreIntegratedHeatReal 𝔛 P A H 0 = ContinuousLinearMap.id ℂ E := by
  simp only [complexFibreIntegratedHeatReal, Real.toNNReal_zero,
    complexFibreIntegratedHeatNNReal, hilbertBasisDiagonalHeat_zero]

theorem complexFibreIntegratedHeatReal_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    complexFibreIntegratedHeatReal 𝔛 P A H (s + t) =
      (complexFibreIntegratedHeatReal 𝔛 P A H s).comp
        (complexFibreIntegratedHeatReal 𝔛 P A H t) := by
  simp only [complexFibreIntegratedHeatReal, Real.toNNReal_add hs ht,
    complexFibreIntegratedHeatNNReal, hilbertBasisDiagonalHeat_add]

theorem complexFibreIntegratedHeatReal_continuous (f : E) :
    Continuous (fun t : ℝ => complexFibreIntegratedHeatReal 𝔛 P A H t f) :=
  (hilbertBasisDiagonalHeat_continuous B eigenvalue hEigenvalue f).comp continuous_real_toNNReal

theorem complexFibreIntegratedHeatReal_initial (f : E) :
    Filter.Tendsto (fun t : ℝ => complexFibreIntegratedHeatReal 𝔛 P A H t f)
      (𝓝 0) (𝓝 f) := by
  simpa only [complexFibreIntegratedHeatReal_zero, ContinuousLinearMap.id_apply] using
    (complexFibreIntegratedHeatReal_continuous 𝔛 P A H f).tendsto 0

end ArithCoh.Archimedean.AtlasPort