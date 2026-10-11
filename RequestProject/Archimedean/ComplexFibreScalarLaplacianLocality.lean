module

public import RequestProject.Archimedean.ComplexFibreSmoothScalarLaplacian

set_option autoImplicit false

/-! Genuine locality of the original scalar Laplacian at physical points.
This transports an actual harmonic exterior datum through a proved smooth
extension germ, without assuming an operator comparison for that extension. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter
open ArithCoh.Curves
open scoped ContDiff Topology
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance scalarLaplacianLocalityTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- An actual scalar germ at an inverse-chart point gives equality of the
literal real Hessian traces in the original coordinate. -/
theorem complexFibreScalarInChart_laplacian_germ
    (F f : ComplexRationalPoint C σ → ℂ)
    (j : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O j).target)
    (he : F =ᶠ[𝓝 ((complexFibreLineFrameChart C σ hSmooth O j).symm z)] f) :
    localEuclideanLaplacian (complexFibreScalarInChart C σ hSmooth F j.center) z =
      localEuclideanLaplacian (complexFibreScalarInChart C σ hSmooth f j.center) z := by
  have hc := (complexFibreLineFrameChart C σ hSmooth O j).symm.continuousOn.continuousAt
    ((complexFibreLineFrameChart C σ hSmooth O j).open_target.mem_nhds hz)
  have hg : complexFibreScalarInChart C σ hSmooth F j.center =ᶠ[𝓝 z]
      complexFibreScalarInChart C σ hSmooth f j.center := he.comp_tendsto hc.tendsto
  have hd := (hg.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  exact congrArg (fun d : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ) => d 1 1 + d Complex.I Complex.I) hd

/-- A locally harmonic scalar datum makes the actual constructed smooth
Laplacian of any genuine agreeing extension vanish at that physical point. -/
theorem complexFibreSmoothScalarLaplacian_zero_of_germ
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (F : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (f : ComplexRationalPoint C σ → ℂ) (p : ComplexRationalPoint C σ)
    (he : F.val =ᶠ[𝓝 p] f)
    (hharm : localEuclideanLaplacian (complexFibreScalarInChart C σ hSmooth f p)
      ((complexFibreGlobalChartAt C σ hSmooth p) p) = 0) :
    (complexFibreSmoothScalarLaplacian C σ hSmooth A F).val p = 0 := by
  let j := complexFibreCanonicalUnitFrameChart C σ p
  let φ := complexFibreLineFrameChart C σ hSmooth O j
  have hp : p ∈ φ.source := complexFibreLineFrameChart_mem_source C σ hSmooth O j
  have hz : φ p ∈ φ.target := φ.map_source hp
  have hF := complexFibreSmoothScalarLaplacian_in_chart C σ hSmooth A F j (φ p) hz
  change (complexFibreSmoothScalarLaplacian C σ hSmooth A F).val (φ.symm (φ p)) = _ at hF
  rw [φ.left_inv hp] at hF
  have hg : F.val =ᶠ[𝓝 (φ.symm (φ p))] f := by rwa [φ.left_inv hp]
  have hl := complexFibreScalarInChart_laplacian_germ C σ hSmooth F.val f j (φ p) hz hg
  rw [hl] at hF
  have hzero : localEuclideanLaplacian (complexFibreScalarInChart C σ hSmooth f j.center)
      (φ p) = 0 := hharm
  rw [hzero, mul_zero] at hF
  exact hF

end ArithCoh.Archimedean
end
