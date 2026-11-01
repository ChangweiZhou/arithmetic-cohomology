module

public import RequestProject.Jorgenson.UniformHeat.UChart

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

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  {C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (genericFibreMap C)}

local instance polyakovUnconditionalPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

section General

variable {L : C.X.Modules} (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- **The `u`-uniform Seeley bound holds** for every smooth weight. -/
theorem ComplexFibreSmoothWeight.uniformSeeley (W : ComplexFibreSmoothWeight C σ hSmooth L) :
    W.UniformSeeley P A H :=
  UHG.uniformSeeley_of_uniformKernelSeeley P A H W (UHG.L.uniformKernelSeeley P A H W)

/-- **Polyakov's formula on `X_σ` (curvature form), unconditional.** -/
theorem ComplexFibreSmoothWeight.polyakov_surface_curvature_unconditional
    (W : ComplexFibreSmoothWeight C σ hSmooth L) :
    Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth L P (W.conformalArea A 1) H) -
      Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth L P A H) =
      (∫ u in (0 : ℝ)..1, W.zeroModeTrace P A H u) -
        (1 / (12 * Real.pi)) *
          ((complexFibreWeightedCurvatureIntegral C σ hSmooth L P A (W.charts P)).re -
            (W.weightedLaplacianIntegral P (W.charts P)).re / 4) +
        (complexFibreWeightedHeatLineLogIntegral C σ hSmooth L P H (W.charts P)).re /
          (8 * Real.pi) :=
  W.polyakov_surface_V_curvature P A H (W.uniformSeeley P A H)

end General

section Scalar

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "Hc" => complexFibreCanonicalUnitMetric C σ hSmooth

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-- **Polyakov's formula for the scalar Laplacian on `X_σ`, unconditional** (only connectedness
of `X_σ` is assumed):
`log det Δ_{e^Φ A} - log det Δ_A = log vol(e^Φ A) - log vol(A)
  - (1/12π)(∫ΦK₀dµ₀ - ¼ ∑_i∫Φ_iρ_iΔ_euclΦ_i)`. -/
theorem ComplexFibreSmoothWeight.polyakov_scalar_unconditional
    (hConn : ConnectedSpace (ComplexRationalPoint C σ))
    (W : ComplexFibreSmoothWeight C σ hSmooth O) :
    Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth O P (W.conformalArea A 1) Hc) -
      Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth O P A Hc) =
      Real.log ((complexFibreGlobalAreaMeasure C σ hSmooth O P (W.conformalArea A 1)).real univ) -
        Real.log ((complexFibreGlobalAreaMeasure C σ hSmooth O P A).real univ) -
        (1 / (12 * Real.pi)) *
          ((complexFibreWeightedCurvatureIntegral C σ hSmooth O P A (W.charts P)).re -
            (W.weightedLaplacianIntegral P (W.charts P)).re / 4) :=
  ComplexFibreSmoothWeight.polyakov_scalar P A hConn W (W.uniformSeeley P A Hc)

end Scalar

end ArithCoh.Archimedean
