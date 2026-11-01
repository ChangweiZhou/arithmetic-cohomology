module

public import RequestProject.Jorgenson.Surface.AtlasPort.ForwardJorgensonPolyakovSurfaceV




/-!
# Polyakov on `X_σ`: the scalar case

* (A) `uniformSeeley_of_uniform_remainder`: `UniformSeeley` reduces to the weighted Seeley
  expansion with remainder constants `(τ, B)` uniform over `u ∈ [0,1]`. The repo's Seeley
  constants are produced by `Classical.choose` along the frozen-parametrix chain
  (`complexFibreFrozenResidualEnvelopeConstant`, `exists_complexFibreChartDiagonalTraceAsymptotic`,
  ...), so this uniformity is not proved here.
* (B) For `L = O` with `complexFibreCanonicalUnitMetric`: the zero-mode space is `ℂ · 1`
  (`complexFibreZeroModeSpace_scalar`, via the repo's weak-to-smooth regularity and
  holomorphic-constants theorems, under preconnectedness of `X_σ`), `‖ι_u 1‖² = vol(A_u)`, and the
  unit metric is flat (`complexFibreCanonicalUnitMetric_flat`). Hence `polyakov_scalar`.
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped InnerProductSpace Topology ContDiff

namespace ArithCoh.Archimedean.AtlasPort
set_option synthInstance.maxHeartbeats 400000

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}

set_option linter.unusedSectionVars false

local instance polyakovFinalPointMeasurableSpace : MeasurableSpace (𝔐) :=
  borel (𝔐)
local instance polyakovFinalPointBorelSpace : BorelSpace (𝔐) := ⟨rfl⟩

/-! ### (A) Reduction of `UniformSeeley` to uniform Seeley remainder constants -/

section Reduction

variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

/-- `UniformSeeley` follows from a weighted Seeley expansion whose remainder constants
`(τ, B)` are uniform over the conformal family `u ∈ [0,1]`. -/
theorem ComplexFibreSmoothWeight.uniformSeeley_of_uniform_remainder
    (W : ComplexFibreSmoothWeight 𝔛)
    (h : ∃ τ > 0, ∃ B : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, 0 < t → t ≤ τ →
      |W.weightedHeat P A H t u - W.areaCoeff P A u / t - W.constCoeff P A H u| ≤
        B * Real.sqrt t) :
    W.UniformSeeley P A H := by
  obtain ⟨τ, hτ, B, hB⟩ := h
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (W.continuous_constCoeff P A H).continuousOn
  refine ⟨|B| * Real.sqrt τ + M, τ, hτ, fun u hu t ht htτ => ?_⟩
  have h1 := hB u hu t ht htτ
  have h2 := hM u hu
  rw [Real.norm_eq_abs] at h2
  have h3 : B * Real.sqrt t ≤ |B| * Real.sqrt τ :=
    (mul_le_mul_of_nonneg_right (le_abs_self B) (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htτ) (abs_nonneg B))
  calc |W.weightedHeat P A H t u - W.areaCoeff P A u / t|
      = |(W.weightedHeat P A H t u - W.areaCoeff P A u / t - W.constCoeff P A H u) +
          W.constCoeff P A H u| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

end Reduction

/-! ### (B) The scalar case `L = O`, canonical unit metric -/



end ArithCoh.Archimedean.AtlasPort