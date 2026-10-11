module

public import RequestProject.Archimedean.ComplexFibreScalarCompactChartExtension
public import RequestProject.Archimedean.WentworthScalarCoordinateEnergy

set_option autoImplicit false

/-! A genuine real smooth scalar has a constructed real smooth plane extension
near a compact original coordinate region, preserving its actual dbar and
Laplacian coefficients. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter
open ArithCoh.Curves
open scoped ContDiff Topology Distributions
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance scalarRealChartExtensionTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The real part of the constructed compact coordinate extension. -/
def complexFibreScalarRealChartExtension
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ O) (B : Set ℂ) (hB : IsCompact B)
    (hBj : B ⊆ (complexFibreLineFrameChart C σ hSmooth O j).target) : ℂ → ℝ :=
  Complex.reCLM ∘ complexFibreScalarCompactChartExtension C σ hSmooth f j B hB hBj

theorem complexFibreScalarRealChartExtension_smooth
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ O) (B : Set ℂ) (hB : IsCompact B)
    (hBj : B ⊆ (complexFibreLineFrameChart C σ hSmooth O j).target) :
    ContDiff ℝ ∞ (complexFibreScalarRealChartExtension C σ hSmooth f j B hB hBj) :=
  Complex.reCLM.contDiff.comp
    (complexFibreScalarCompactChartExtension C σ hSmooth f j B hB hBj).contDiff

/-- The real-valued premise is on the original geometric scalar itself. -/
theorem complexFibreScalarRealChartExtension_germ
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) (hf : ∀ p, (f.val p).im = 0)
    (j : ComplexFibreLineFrameChartIndex C σ O) (B : Set ℂ) (hB : IsCompact B)
    (hBj : B ⊆ (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (fun z => (complexFibreScalarRealChartExtension C σ hSmooth f j B hB hBj z : ℂ))
      =ᶠ[𝓝ˢ B] complexFibreScalarInChart C σ hSmooth f.val j.center := by
  filter_upwards [complexFibreScalarCompactChartExtension_germ C σ hSmooth f j B hB hBj]
    with z hz
  change ((complexFibreScalarCompactChartExtension C σ hSmooth f j B hB hBj z).re : ℂ) = _
  rw [hz]
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im, complexFibreScalarInChart, Function.comp_apply, hf]

theorem complexFibreScalarRealChartExtension_dbar
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) (hf : ∀ p, (f.val p).im = 0)
    (j : ComplexFibreLineFrameChartIndex C σ O) (B : Set ℂ) (hB : IsCompact B)
    (hBj : B ⊆ (complexFibreLineFrameChart C σ hSmooth O j).target)
    (z : ℂ) (hz : z ∈ B) :
    localDbar (complexFibreScalarInChart C σ hSmooth f.val j.center) z =
      localDbar (fun w => (complexFibreScalarRealChartExtension C σ hSmooth f j B hB hBj w : ℂ)) z := by
  have he := (complexFibreScalarRealChartExtension_germ C σ hSmooth f hf j B hB hBj).filter_mono
    (nhds_le_nhdsSet hz)
  exact congrArg dbarCoefficient he.fderiv_eq.symm

/-- The original coordinate Laplacian is the complex cast of the actual
Cartesian Laplacian of the constructed real extension. -/
theorem complexFibreScalarRealChartExtension_laplacian
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) (hf : ∀ p, (f.val p).im = 0)
    (j : ComplexFibreLineFrameChartIndex C σ O) (B : Set ℂ) (hB : IsCompact B)
    (hBj : B ⊆ (complexFibreLineFrameChart C σ hSmooth O j).target)
    (p : WentworthCollar.Plane) (hp : WentworthCollar.complexCoordinate p ∈ B) :
    localEuclideanLaplacian (complexFibreScalarInChart C σ hSmooth f.val j.center)
        (WentworthCollar.complexCoordinate p) =
      (WentworthCollar.laplace
        ((complexFibreScalarRealChartExtension C σ hSmooth f j B hB hBj) ∘
          WentworthCollar.complexCoordinate) p : ℂ) := by
  let u := complexFibreScalarRealChartExtension C σ hSmooth f j B hB hBj
  have hu : ContDiff ℝ 2 u :=
    contDiff_infty.mp (complexFibreScalarRealChartExtension_smooth C σ hSmooth f j B hB hBj) 2
  have he := (complexFibreScalarRealChartExtension_germ C σ hSmooth f hf j B hB hBj).filter_mono
    (nhds_le_nhdsSet hp)
  have hd := (he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  change localEuclideanLaplacian _ _ = (WentworthCollar.laplace (u ∘ _) p : ℂ)
  calc
    _ = localEuclideanLaplacian (Complex.ofRealCLM ∘ u) (WentworthCollar.complexCoordinate p) := by
      unfold localEuclideanLaplacian
      rw [← hd]
      rfl
    _ = Laplacian.laplacian (Complex.ofRealCLM ∘ u) (WentworthCollar.complexCoordinate p) :=
      localEuclideanLaplacian_eq_mathlib _ _
    _ = Complex.ofRealCLM (Laplacian.laplacian u (WentworthCollar.complexCoordinate p)) :=
      hu.contDiffAt.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
    _ = _ := congrArg Complex.ofReal (WentworthCollar.laplace_complexCoordinate hu p).symm

end ArithCoh.Archimedean
end
