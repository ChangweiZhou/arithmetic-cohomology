module

public import RequestProject.Archimedean.ComplexFibreScalarExteriorExtension
public import RequestProject.Archimedean.ComplexFibreLineMetricLocalBounds

set_option autoImplicit false

/-! Specialization of the constructed smooth extension to the actual compact
exterior of an original coordinate disk, including its boundary circle. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter
open ArithCoh.Curves
open scoped ContDiff Topology
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance scalarCoordinateExteriorTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- An actual exterior datum smooth on an open neighborhood of the closed
coordinate-disk exterior extends to an original global real smooth scalar,
with equality on a neighborhood of the entire exterior and its boundary. -/
theorem exists_complexFibreScalarCoordinateExteriorExtension
    (j : ComplexFibreLineFrameChartIndex C σ O) (b : ℝ)
    (hBj : Metric.ball (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (U : Set (ComplexRationalPoint C σ)) (hU : IsOpen U)
    (hUcap : ((complexFibreLineFrameChart C σ hSmooth O j).symm ''
      Metric.ball (0 : ℂ) (Real.exp b))ᶜ ⊆ U)
    (f : ComplexRationalPoint C σ → ℂ)
    (hf : letI := complexFibreChartedSpace C σ hSmooth
      ContMDiffOn (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) ∞ f U)
    (hreal : ∀ p ∈ U, (f p).im = 0) :
    ∃ F : complexFibreSmoothScalarSubmodule C σ hSmooth,
      F.val =ᶠ[𝓝ˢ (((complexFibreLineFrameChart C σ hSmooth O j).symm ''
        Metric.ball (0 : ℂ) (Real.exp b))ᶜ)] f ∧
      (∀ p, (F.val p).im = 0) := by
  have hc := ((complexFibreLineFrameChart C σ hSmooth O j).isOpen_image_symm_of_subset_target Metric.isOpen_ball hBj).isClosed_compl
  exact exists_complexFibreScalarExteriorExtension C σ hSmooth f _ U hc hU hUcap hf hreal

end ArithCoh.Archimedean
end
