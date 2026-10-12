module

public import RequestProject.Archimedean.ComplexFibreScalarCoordinateExteriorExtension
public import RequestProject.Archimedean.ComplexFibreScalarLaplacianLocality

set_option autoImplicit false

/-! Constructing the global scalar required by compact-cap Green subtraction
from genuine smooth real exterior harmonic data. Harmonicity is preserved on
the exterior by an actual neighborhood equality and literal Hessian locality;
no extension or closed-operator harmonicity is supplied as an extra witness. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter
open ArithCoh.Curves
open scoped ContDiff Topology
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance scalarHarmonicExteriorTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The original global extension is constructed. It agrees near the entire
closed exterior, is real everywhere, and its genuine smooth T*T representative
vanishes on the exterior of the closed coordinate disk. The inside extension
is not asserted to be harmonic. -/
theorem exists_complexFibreScalarHarmonicExteriorExtension
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (j : ComplexFibreLineFrameChartIndex C σ O) (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (U : Set (ComplexRationalPoint C σ)) (hU : IsOpen U)
    (hUcap : ((complexFibreLineFrameChart C σ hSmooth O j).symm ''
      Metric.ball (0 : ℂ) (Real.exp b))ᶜ ⊆ U)
    (f : ComplexRationalPoint C σ → ℂ)
    (hf : letI := complexFibreChartedSpace C σ hSmooth
      ContMDiffOn (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) ∞ f U)
    (hreal : ∀ p ∈ U, (f p).im = 0)
    (hharm : ∀ p, p ∉ (complexFibreLineFrameChart C σ hSmooth O j).symm ''
      Metric.closedBall (0 : ℂ) (Real.exp b) →
        localEuclideanLaplacian (complexFibreScalarInChart C σ hSmooth f p)
          ((complexFibreGlobalChartAt C σ hSmooth p) p) = 0) :
    ∃ F : complexFibreSmoothScalarSubmodule C σ hSmooth,
      F.val =ᶠ[𝓝ˢ (((complexFibreLineFrameChart C σ hSmooth O j).symm ''
        Metric.ball (0 : ℂ) (Real.exp b))ᶜ)] f ∧
      (∀ p, (F.val p).im = 0) ∧
      (∀ p, p ∉ (complexFibreLineFrameChart C σ hSmooth O j).symm ''
        Metric.closedBall (0 : ℂ) (Real.exp b) →
          (complexFibreSmoothScalarLaplacian C σ hSmooth A F).val p = 0) := by
  obtain ⟨F, hF, hr⟩ := exists_complexFibreScalarCoordinateExteriorExtension
    C σ hSmooth j b (Metric.ball_subset_closedBall.trans hBj) U hU hUcap f hf hreal
  refine ⟨F, hF, hr, ?_⟩
  intro p hp
  have hpS : p ∈ ((complexFibreLineFrameChart C σ hSmooth O j).symm ''
      Metric.ball (0 : ℂ) (Real.exp b))ᶜ := by
    rintro ⟨z, hz, hzp⟩
    exact hp ⟨z, Metric.ball_subset_closedBall hz, hzp⟩
  exact complexFibreSmoothScalarLaplacian_zero_of_germ C σ hSmooth A F f p
    (hF.filter_mono (nhds_le_nhdsSet hpS)) (hharm p hp)

end ArithCoh.Archimedean
end
