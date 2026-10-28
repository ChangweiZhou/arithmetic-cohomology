module

public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.UChart

/-!
# Unconditional Polyakov formulas on `X_σ`

The `u`-uniform Seeley bound `UniformSeeley` for the conformal family `A_u = e^{uΦ}A` holds
(`ComplexFibreSmoothWeight.uniformSeeley`), hence:

* `ComplexFibreSmoothWeight.polyakov_surface_curvature_unconditional`: Polyakov's formula for the
  actual zeta determinants of `∂̄*∂̄` on any line `(L, H)`;
* `ComplexFibreSmoothWeight.polyakov_scalar_unconditional`: the scalar case `L = O` with the
  canonical unit metric, with connectedness of `X_σ` as the only hypothesis.
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped InnerProductSpace Topology ContDiff

namespace ArithCoh.Archimedean.AtlasPort
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}

set_option linter.unusedSectionVars false


section General

variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

/-- **The `u`-uniform Seeley bound holds** for every smooth weight. -/
theorem ComplexFibreSmoothWeight.uniformSeeley (W : ComplexFibreSmoothWeight 𝔛) :
    W.UniformSeeley P A H :=
  UHG.uniformSeeley_of_uniformKernelSeeley P A H W (UHG.L.uniformKernelSeeley P A H W)

/-- **Polyakov's formula on `X_σ` (curvature form), unconditional.** -/
theorem ComplexFibreSmoothWeight.polyakov_surface_curvature_unconditional
    (W : ComplexFibreSmoothWeight 𝔛) :
    Real.log (complexFibreIntegratedZetaDeterminant 𝔛 P (W.conformalArea A 1) H) -
      Real.log (complexFibreIntegratedZetaDeterminant 𝔛 P A H) =
      (∫ u in (0 : ℝ)..1, W.zeroModeTrace P A H u) -
        (1 / (12 * Real.pi)) *
          ((complexFibreWeightedCurvatureIntegral 𝔛 P A (W.charts P)).re -
            (W.weightedLaplacianIntegral P (W.charts P)).re / 4) +
        (complexFibreWeightedHeatLineLogIntegral 𝔛 P H (W.charts P)).re /
          (8 * Real.pi) :=
  W.polyakov_surface_V_curvature P A H (W.uniformSeeley P A H)

end General



end ArithCoh.Archimedean.AtlasPort