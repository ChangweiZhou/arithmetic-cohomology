module

public import RequestProject.Jorgenson.Surface.AtlasPort.ChartKernelTransport
public import RequestProject.Jorgenson.Surface.AtlasPort.SmoothAreaDensity
public import RequestProject.Jorgenson.Surface.AtlasPort.SmoothLineMetric
public import RequestProject.Archimedean.ChartComplexCutoff
public import RequestProject.Archimedean.ChartCompactResidualKernel

/-! Literal kernels on the original finite chart array. The receiving
partition weight and original line-frame multiplier are retained by the
transport. The local target is already the square of the genuine cutoff.
The larger receiving cutoff equals one on this support and contributes no
additional target factor. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set

open scoped ContDiff Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

def complexFibreFrozenLocalPlaneKernel (j : P.frames) (t : ℝ) (x y : ℂ) : ℂ :=
  if 0 < t then
    (chartSourceFrozenHeatKernel (A.weight j.val)
      (chartRealCutoffSquare (complexFibrePartitionTargetCutoff 𝔛 P j))
      (complexFibrePartitionTargetCutoff 𝔛 P j) t x y : ℂ)
  else 0

def complexFibreFrozenResidualLocalPlaneKernel (j : P.frames) : ℝ → ℂ → ℂ → ℂ :=
  chartCompactResidualKernel (A.weight j.val) (H.weight j.val)
    (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val)
    (postcompComplex (chartRealCutoffSquare (complexFibrePartitionTargetCutoff 𝔛 P j)))
    (postcompComplex (complexFibrePartitionTargetCutoff 𝔛 P j))

def complexFibreFrozenChartKernel (i j : P.frames) : ℝ → ℂ → ℂ → ℂ :=
  complexFibreChartKernelTransport 𝔛 P i j
    (complexFibreFrozenLocalPlaneKernel 𝔛 P A j)

def complexFibreFrozenResidualChartKernel (i j : P.frames) : ℝ → ℂ → ℂ → ℂ :=
  complexFibreChartKernelTransport 𝔛 P i j
    (complexFibreFrozenResidualLocalPlaneKernel 𝔛 P A H j)

theorem complexFibreFrozenLocalPlaneKernel_target_zero (j : P.frames) (t : ℝ) {x : ℂ}
    (hx : x ∉ tsupport (complexFibrePartitionTargetCutoff 𝔛 P j)) (y : ℂ) :
    complexFibreFrozenLocalPlaneKernel 𝔛 P A j t x y = 0 := by
  have hsq : x ∉ tsupport (chartRealCutoffSquare
      (complexFibrePartitionTargetCutoff 𝔛 P j)) :=
    fun hs => hx (chartRealCutoffSquare_support _ hs)
  simp only [complexFibreFrozenLocalPlaneKernel,
    chartSourceFrozenHeatKernel_target_zero _ _ _ t hsq y, Complex.ofReal_zero, ite_self]

theorem complexFibreFrozenResidualLocalPlaneKernel_target_zero (j : P.frames) (t : ℝ) {x : ℂ}
    (hx : x ∉ tsupport (complexFibrePartitionTargetCutoff 𝔛 P j)) (y : ℂ) :
    complexFibreFrozenResidualLocalPlaneKernel 𝔛 P A H j t x y = 0 := by
  apply chartCompactResidualKernel_target_zero
  exact fun hs => hx (postcompComplex_square_support _ hs)

theorem complexFibreFrozenChartKernel_target_zero (i j : P.frames) (t : ℝ) {x : ℂ}
    (hx : x ∉ complexFibreCutoffOverlapCompact 𝔛 P i j) (y : ℂ) :
    complexFibreFrozenChartKernel 𝔛 P A i j t x y = 0 :=
  complexFibreChartKernelTransport_target_zero 𝔛 P i j _ t y
    (fun z hz => complexFibreFrozenLocalPlaneKernel_target_zero 𝔛 P A j t hz y) hx

theorem complexFibreFrozenResidualChartKernel_target_zero (i j : P.frames) (t : ℝ) {x : ℂ}
    (hx : x ∉ complexFibreCutoffOverlapCompact 𝔛 P i j) (y : ℂ) :
    complexFibreFrozenResidualChartKernel 𝔛 P A H i j t x y = 0 :=
  complexFibreChartKernelTransport_target_zero 𝔛 P i j _ t y
    (fun z hz => complexFibreFrozenResidualLocalPlaneKernel_target_zero 𝔛 P A H j t hz y) hx

theorem complexFibreFrozenResidualLocalPlaneKernel_gaussian_bound (j : P.frames) :
    ∃ B > 0, ∃ c > 0, ∀ t > 0, ∀ x y,
      ‖complexFibreFrozenResidualLocalPlaneKernel 𝔛 P A H j t x y‖ ≤
        B * (1 + 1 / Real.sqrt t) * chartFrozenHeatGaussian c t (x - y) := by
  apply exists_chartCompactResidualKernel_gaussian_bound
  intro y
  rw [postcompComplex_norm]
  exact complexFibrePartitionTargetCutoff_norm_le 𝔛 P j y

end ArithCoh.Archimedean.AtlasPort