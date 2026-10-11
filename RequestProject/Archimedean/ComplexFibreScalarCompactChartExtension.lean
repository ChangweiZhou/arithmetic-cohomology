module

public import RequestProject.Archimedean.ComplexFibreScalarUnitCore
public import RequestProject.Archimedean.ComplexFibreLineMetricLocalBounds
public import RequestProject.Archimedean.ChartCompactTargetCutoff
public import RequestProject.Archimedean.ChartSupportedCoefficientTest

set_option autoImplicit false

/-! Original globally smooth scalar functions admit actual compactly supported
smooth plane extensions of their chart representatives near any compact subset
of the chart target. This supplies literal global C² disk-Green inputs while
preserving the actual first and second coordinate derivatives. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter
open ArithCoh.Curves
open scoped ContDiff Topology Distributions
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance scalarCompactChartExtensionTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The extension is constructed by an actual compact cutoff equal to one on
a neighborhood of the given compact coordinate set. -/
def complexFibreScalarCompactChartExtension
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (B : Set ℂ) (hB : IsCompact B)
    (hBj : B ⊆ (complexFibreLineFrameChart C σ hSmooth O j).target) :
    𝓓(complexFibreLineFrameTarget C σ hSmooth O j, ℂ) := by
  let Ω := complexFibreLineFrameTarget C σ hSmooth O j
  let ψ := chartCompactTargetCutoff Ω B hB hBj
  apply chartSupportedCoefficientTest ψ ψ.contDiff ψ.hasCompactSupport ψ.tsupport_subset
    (complexFibreScalarInChart C σ hSmooth f.val j.center)
  intro z hz
  exact (complexFibreScalarInChart_contDiffAt C σ hSmooth f.val j.center z
    f.property hz.1).contDiffWithinAt

/-- Equality holds on a genuine neighborhood of the whole compact set, not
merely at its points; this is what licenses the derivative identifications. -/
theorem complexFibreScalarCompactChartExtension_germ
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (B : Set ℂ) (hB : IsCompact B)
    (hBj : B ⊆ (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (complexFibreScalarCompactChartExtension C σ hSmooth f j B hB hBj : ℂ → ℂ)
      =ᶠ[𝓝ˢ B] complexFibreScalarInChart C σ hSmooth f.val j.center := by
  have he := chartCompactTargetCutoff_eq_one_nhds
    (complexFibreLineFrameTarget C σ hSmooth O j) B hB hBj
  filter_upwards [he] with z hz
  change chartCompactTargetCutoff (complexFibreLineFrameTarget C σ hSmooth O j) B hB hBj z •
    complexFibreScalarInChart C σ hSmooth f.val j.center z = _
  rw [hz, one_smul]

/-- Every compact original coordinate region has a constructed globally smooth
plane representative equal to the original scalar on a neighborhood. -/
theorem exists_complexFibreScalarCompactChartExtension
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (B : Set ℂ) (hB : IsCompact B)
    (hBj : B ⊆ (complexFibreLineFrameChart C σ hSmooth O j).target) :
    ∃ F : ℂ → ℂ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      F =ᶠ[𝓝ˢ B] complexFibreScalarInChart C σ hSmooth f.val j.center :=
  ⟨complexFibreScalarCompactChartExtension C σ hSmooth f j B hB hBj,
    (complexFibreScalarCompactChartExtension C σ hSmooth f j B hB hBj).contDiff,
    (complexFibreScalarCompactChartExtension C σ hSmooth f j B hB hBj).hasCompactSupport,
    complexFibreScalarCompactChartExtension_germ C σ hSmooth f j B hB hBj⟩

theorem complexFibreScalarCompactChartExtension_fderiv
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (B : Set ℂ) (hB : IsCompact B)
    (hBj : B ⊆ (complexFibreLineFrameChart C σ hSmooth O j).target)
    (z : ℂ) (hz : z ∈ B) :
    fderiv ℝ (complexFibreScalarCompactChartExtension C σ hSmooth f j B hB hBj) z =
      fderiv ℝ (complexFibreScalarInChart C σ hSmooth f.val j.center) z :=
  ((complexFibreScalarCompactChartExtension_germ C σ hSmooth f j B hB hBj).filter_mono
    (nhds_le_nhdsSet hz)).fderiv_eq

theorem complexFibreScalarCompactChartExtension_second_fderiv
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (B : Set ℂ) (hB : IsCompact B)
    (hBj : B ⊆ (complexFibreLineFrameChart C σ hSmooth O j).target)
    (z : ℂ) (hz : z ∈ B) :
    fderiv ℝ (fderiv ℝ (complexFibreScalarCompactChartExtension C σ hSmooth f j B hB hBj)) z =
      fderiv ℝ (fderiv ℝ (complexFibreScalarInChart C σ hSmooth f.val j.center)) z := by
  have he := (complexFibreScalarCompactChartExtension_germ C σ hSmooth f j B hB hBj).filter_mono
    (nhds_le_nhdsSet hz)
  exact (he.fderiv (𝕜 := ℝ)).fderiv_eq

end ArithCoh.Archimedean
