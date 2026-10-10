module

public import RequestProject.Archimedean.ComplexFibreChartKernelTransport
public import RequestProject.Archimedean.ComplexFibreSmoothAreaDensity
public import RequestProject.Archimedean.ComplexFibreSmoothLineMetric
public import RequestProject.Archimedean.ChartComplexCutoff
public import RequestProject.Archimedean.ChartCompactResidualKernel

/-! Literal kernels on the original finite chart array. The receiving
partition weight and original line-frame multiplier are retained by the
transport. The local target is already the square of the genuine cutoff.
The larger receiving cutoff equals one on this support and contributes no
additional target factor. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenArrayKernelPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

def complexFibreFrozenLocalPlaneKernel (j : P.frames) (t : ℝ) (x y : ℂ) : ℂ :=
  if 0 < t then
    (chartSourceFrozenHeatKernel (A.weight j.val)
      (chartRealCutoffSquare (complexFibrePartitionTargetCutoff C σ hSmooth L P j))
      (complexFibrePartitionTargetCutoff C σ hSmooth L P j) t x y : ℂ)
  else 0

def complexFibreFrozenResidualLocalPlaneKernel (j : P.frames) : ℝ → ℂ → ℂ → ℂ :=
  chartCompactResidualKernel (A.weight j.val) (H.weight j.val)
    (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val)
    (postcompComplex (chartRealCutoffSquare (complexFibrePartitionTargetCutoff C σ hSmooth L P j)))
    (postcompComplex (complexFibrePartitionTargetCutoff C σ hSmooth L P j))

def complexFibreFrozenChartKernel (i j : P.frames) : ℝ → ℂ → ℂ → ℂ :=
  complexFibreChartKernelTransport C σ hSmooth L P i j
    (complexFibreFrozenLocalPlaneKernel C σ hSmooth L P A j)

def complexFibreFrozenResidualChartKernel (i j : P.frames) : ℝ → ℂ → ℂ → ℂ :=
  complexFibreChartKernelTransport C σ hSmooth L P i j
    (complexFibreFrozenResidualLocalPlaneKernel C σ hSmooth L P A H j)

theorem complexFibreFrozenLocalPlaneKernel_target_zero (j : P.frames) (t : ℝ) {x : ℂ}
    (hx : x ∉ tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j)) (y : ℂ) :
    complexFibreFrozenLocalPlaneKernel C σ hSmooth L P A j t x y = 0 := by
  have hsq : x ∉ tsupport (chartRealCutoffSquare
      (complexFibrePartitionTargetCutoff C σ hSmooth L P j)) :=
    fun hs => hx (chartRealCutoffSquare_support _ hs)
  simp only [complexFibreFrozenLocalPlaneKernel,
    chartSourceFrozenHeatKernel_target_zero _ _ _ t hsq y, Complex.ofReal_zero, ite_self]

theorem complexFibreFrozenResidualLocalPlaneKernel_target_zero (j : P.frames) (t : ℝ) {x : ℂ}
    (hx : x ∉ tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j)) (y : ℂ) :
    complexFibreFrozenResidualLocalPlaneKernel C σ hSmooth L P A H j t x y = 0 := by
  apply chartCompactResidualKernel_target_zero
  exact fun hs => hx (postcompComplex_square_support _ hs)

theorem complexFibreFrozenChartKernel_target_zero (i j : P.frames) (t : ℝ) {x : ℂ}
    (hx : x ∉ complexFibreCutoffOverlapCompact C σ hSmooth L P i j) (y : ℂ) :
    complexFibreFrozenChartKernel C σ hSmooth L P A i j t x y = 0 :=
  complexFibreChartKernelTransport_target_zero C σ hSmooth L P i j _ t y
    (fun z hz => complexFibreFrozenLocalPlaneKernel_target_zero C σ hSmooth L P A j t hz y) hx

theorem complexFibreFrozenResidualChartKernel_target_zero (i j : P.frames) (t : ℝ) {x : ℂ}
    (hx : x ∉ complexFibreCutoffOverlapCompact C σ hSmooth L P i j) (y : ℂ) :
    complexFibreFrozenResidualChartKernel C σ hSmooth L P A H i j t x y = 0 :=
  complexFibreChartKernelTransport_target_zero C σ hSmooth L P i j _ t y
    (fun z hz => complexFibreFrozenResidualLocalPlaneKernel_target_zero C σ hSmooth L P A H j t hz y) hx

theorem complexFibreFrozenResidualLocalPlaneKernel_gaussian_bound (j : P.frames) :
    ∃ B > 0, ∃ c > 0, ∀ t > 0, ∀ x y,
      ‖complexFibreFrozenResidualLocalPlaneKernel C σ hSmooth L P A H j t x y‖ ≤
        B * (1 + 1 / Real.sqrt t) * chartFrozenHeatGaussian c t (x - y) := by
  apply exists_chartCompactResidualKernel_gaussian_bound
  intro y
  rw [postcompComplex_norm]
  exact complexFibrePartitionTargetCutoff_norm_le C σ hSmooth L P j y

end ArithCoh.Archimedean
