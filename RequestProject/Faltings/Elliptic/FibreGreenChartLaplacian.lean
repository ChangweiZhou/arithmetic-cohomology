module

public import RequestProject.Archimedean.ComplexFibreNormalizedGreenGermLaplacian

/-!
# The pointwise equation of the M14 potential off the pole (item 3 of M20b/M20d)

For the constructed normalized potential `Π_q = complexFibreNormalizedLogPotential … q` and any
frame chart `φ_i` with `p = φ_i⁻¹ z ≠ q`,

`Δ_eucl (Π_q ∘ φ_i⁻¹)(z) = 2π · A_i(z) / V`, `V = μ_A(X)`

(`faltingsElliptic_fibrePotential_chart_laplacian`), and for the Green function
`log G_q = -Re Π_q` the chart Laplacian is `-2π A_i(z)/V`
(`faltingsElliptic_fibreLogGreen_chart_laplacian`).

Weak-to-strong is already done in the repository: off the pole `Π_q` has a smooth global germ
(`complexFibreNormalizedLogPotential_exists_smooth_germ`), and every such germ has Faltings action
`-1/V` (`complexFibreNormalizedLogPotential_smooth_germ_laplacian`, from the test-function identity
of the cutoff logarithm). It remains to read the Faltings action in an arbitrary chart
(`complexFibreSmoothScalarFaltingsLaplacian_in_chart`, coefficient `-(2πA_i)⁻¹`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter
open ArithCoh.Curves ArithCoh.Archimedean
open scoped Topology ContDiff

namespace ArithCoh.Faltings.Elliptic

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance fibreGreenChartLaplacianTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance fibreGreenChartLaplacianMeasurable :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance fibreGreenChartLaplacianBorel :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

/-- The total `A`-area `V = μ_A(X)`. -/
abbrev faltingsEllipticFibreArea : ℝ :=
  Measure.real (complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)
    univ

/-- **Pointwise equation off the pole**: `Δ_eucl (Π_q ∘ φ_i⁻¹)(z) = 2π A_i(z) / V`. -/
theorem faltingsElliptic_fibrePotential_chart_laplacian
    (q : ComplexRationalPoint C σ)
    (i : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).target)
    (hzq : (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).symm z ≠ q) :
    localEuclideanLaplacian (complexFibreScalarInChart C σ hSmooth
        (complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q) i.center) z =
      2 * (Real.pi : ℂ) * (A.weight i z : ℂ) /
        (faltingsEllipticFibreArea C σ hSmooth P A : ℂ) := by
  set φ := complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i
  set x := φ.symm z
  obtain ⟨s, hs⟩ := complexFibreNormalizedLogPotential_exists_smooth_germ C σ hSmooth P A
    hConnected q x hzq
  have hact := complexFibreNormalizedLogPotential_smooth_germ_laplacian C σ hSmooth A P
    hConnected q x hzq s hs
  have hL := complexFibreSmoothScalarFaltingsLaplacian_in_chart C σ hSmooth A s i z hz
  change ((complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) s).val (φ.symm z) = _ at hL
  rw [hact] at hL
  -- germ transport to the chart
  have hc : Tendsto φ.symm (𝓝 z) (𝓝 x) := (φ.symm.continuousAt hz).tendsto
  have hg : complexFibreScalarInChart C σ hSmooth
      (complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q) i.center =ᶠ[𝓝 z]
      complexFibreScalarInChart C σ hSmooth s.val i.center := by
    filter_upwards [hs.comp_tendsto hc] with w hw
    exact hw
  rw [chartClassical_laplacian_congr hg]
  have hA : (A.weight i z : ℂ) ≠ 0 := by
    exact_mod_cast (A.positive i z hz).ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hV : (faltingsEllipticFibreArea C σ hSmooth P A : ℂ) ≠ 0 := by
    exact_mod_cast complexFibreGlobalAreaMeasure_real_univ_ne_zero C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) P A q
  have key : localEuclideanLaplacian (complexFibreScalarInChart C σ hSmooth s.val i.center) z =
      -(2 * (Real.pi : ℂ) * (A.weight i z : ℂ)) * -((faltingsEllipticFibreArea C σ hSmooth P A)⁻¹ : ℝ) := by
    rw [hL]; field_simp
  rw [key]
  push_cast
  field_simp

end ArithCoh.Faltings.Elliptic
