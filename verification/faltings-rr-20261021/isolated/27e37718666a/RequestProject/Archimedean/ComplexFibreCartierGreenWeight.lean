import RequestProject.Archimedean.ComplexFibrePrincipalGreenChartBridge
import RequestProject.Archimedean.ComplexFibreCartierEquationSimpleZero
import RequestProject.Archimedean.ComplexFibreMultiplicativeGreen
import RequestProject.Archimedean.ChartCartierGreenWeight

/-!
# The actual Cartier Green weight at the original pole

An original section generating the actual point-evaluation kernel supplies
its analytic divided-difference unit. Its literal norm and squared norm
remove the simple zero of the constructed Green function. The principal
inverse and the Green inverse live on different point carriers; the preceding
bridge proves their equality after the actual scheme inclusion.

The given positive smooth area and explicit preconnectedness are retained.
This produces a positive smooth local coefficient and its actual quotient
limits. It does not assert a global Cartier line metric or frame descent.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Set Filter TopologicalSpace
open ArithCoh.Curves
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance cartierGreenPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance cartierGreenSectionAlgebra (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  (q : ComplexRationalPoint C σ)
  (W : (complexFibre C σ).Opens)
  (i : W ≤ (complexFibreChosenChart C σ hSmooth q).affineOpen)
  (a : ComplexFibreChartSectionRing C σ hSmooth q)
  (hW : W = (complexFibre C σ).basicOpen a)
  (r : ComplexFibreAffinePoint C σ W)

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O
  (complexFibreCanonicalUnitFrameChart C σ q)
local notation "ψ" => complexFibrePrincipalChart C σ hSmooth q W i a hW r
local notation "ξ" => complexFibreCutoffLogChartPole C σ hSmooth q
local notation "E" => complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth q W i a hW r

/-- The original regular part in the retained Green coordinate. A genuine
function definition avoids notation quotations containing lambda projections. -/
def complexFibreCartierGreenRegularPartInChart (z : ℂ) : ℂ :=
  (complexFibreLogRegularPart C σ hSmooth P A hConnected q).val ((φ).symm z)

/-- The original Green function evaluated at the literal included principal
inverse point. No chart identification is incorporated into this definition. -/
def complexFibreCartierGreenInPrincipalChart (z : ℂ) : ℝ :=
  complexFibreMultiplicativeGreen C σ hSmooth P A hConnected q
    (ComplexFibreAffinePoint.toComplexRationalPoint C σ W ((ψ).symm z))

local notation "R" => complexFibreCartierGreenRegularPartInChart C σ hSmooth P A hConnected q
local notation "G" => complexFibreCartierGreenInPrincipalChart C σ hSmooth P A hConnected q W i a hW r

/-- The Green pole retains exactly the zero normalization of the original
chosen coordinate. This connects the actual Cartier-existence producer at 0. -/
theorem complexFibreCartierGreen_chartPole_eq_zero : ξ = 0 :=
  complexFibreLineFrameChart_center C σ hSmooth O
    (complexFibreCanonicalUnitFrameChart C σ q)

/-- The actual Green regular part is smooth on the principal target after the
proved original-map comparison. No smoothness premise is supplied. -/
theorem complexFibreCartierGreen_regularPart_contDiffAt
    (z : ℂ) (hz : z ∈ (ψ).target) : ContDiffAt ℝ ∞ R z := by
  letI := complexFibreChartedSpace C σ hSmooth
  have ht := complexFibrePrincipalChart_target_subset_green C σ hSmooth q W i a hW r hz
  exact complexFibreScalarInChart_contDiffAt C σ hSmooth
    (complexFibreLogRegularPart C σ hSmooth P A hConnected q).val q z
    (complexFibreLogRegularPart C σ hSmooth P A hConnected q).property ht.1

/-- The Green factorization is transported through the literal affine point
inclusion, rather than postulated for the principal chart. -/
theorem complexFibreCartierGreen_chart_eventuallyEq
    (hξ : ξ ∈ (ψ).target) :
    G =ᶠ[𝓝 ξ] fun z => ‖z - ξ‖ * Real.exp (-(R z).re) := by
  filter_upwards [(ψ).open_target.mem_nhds hξ,
    complexFibreMultiplicativeGreen_chart_eventuallyEq C σ hSmooth P A hConnected q]
    with z hz hg
  dsimp only [complexFibreCartierGreenInPrincipalChart, complexFibreCartierGreenRegularPartInChart]
  rw [complexFibrePrincipalChart_symm_toGlobal_eq_green C σ hSmooth q W i a hW r z hz]
  exact hg

/-- The coefficient uses the divided difference of the original Cartier
section evaluator; no holomorphic unit is supplied as input. -/
def complexFibreCartierGreenNormCoefficient
    (t : ComplexFibreOpenSectionRing C σ W) : ℂ → ℝ :=
  chartCartierGreenNormCoefficient R (dslope (fun z => E z t) ξ)

/-- The squared coefficient is literally exp(-2 Re regularPart)/normSq(unit). -/
def complexFibreCartierGreenWeight
    (t : ComplexFibreOpenSectionRing C σ W) : ℂ → ℝ :=
  chartCartierGreenWeight R (dslope (fun z => E z t) ξ)

variable (t : ComplexFibreOpenSectionRing C σ W)

theorem complexFibreCartierGreenNormCoefficient_sq (z : ℂ) :
    complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected q W i a hW r t z ^ 2 =
      complexFibreCartierGreenWeight C σ hSmooth P A hConnected q W i a hW r t z :=
  chartCartierGreenNormCoefficient_sq _ _ z

theorem complexFibreCartierGreenNormCoefficient_pole :
    complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected q W i a hW r t ξ =
      Real.exp (-((complexFibreLogRegularPart C σ hSmooth P A hConnected q).val q).re) /
        ‖deriv (fun z => E z t) ξ‖ := by
  have hi : (φ).symm ξ = q :=
    (φ).left_inv (complexFibreLineFrameChart_mem_source C σ hSmooth O
      (complexFibreCanonicalUnitFrameChart C σ q))
  change Real.exp (-(R ξ).re) / ‖dslope (fun z => E z t) ξ ξ‖ = _
  dsimp only [complexFibreCartierGreenRegularPartInChart]
  rw [dslope_same, hi]

theorem complexFibreCartierGreenWeight_pole :
    complexFibreCartierGreenWeight C σ hSmooth P A hConnected q W i a hW r t ξ =
      Real.exp (-(2 * ((complexFibreLogRegularPart C σ hSmooth P A hConnected q).val q).re)) /
        Complex.normSq (deriv (fun z => E z t) ξ) := by
  have hi : (φ).symm ξ = q :=
    (φ).left_inv (complexFibreLineFrameChart_mem_source C σ hSmooth O
      (complexFibreCanonicalUnitFrameChart C σ q))
  change Real.exp (-(2 * (R ξ).re)) / Complex.normSq (dslope (fun z => E z t) ξ ξ) = _
  dsimp only [complexFibreCartierGreenRegularPartInChart]
  rw [dslope_same, hi]

variable
  (hξ : complexFibreCutoffLogChartPole C σ hSmooth q ∈
    (complexFibrePrincipalChart C σ hSmooth q W i a hW r).target)
  (hker : RingHom.ker
    (complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth q W i a hW r
      (complexFibreCutoffLogChartPole C σ hSmooth q)).toRingHom = Ideal.span {t})

include hξ hker

/-- This equation includes the original pole, where the section and G both vanish. -/
theorem complexFibreCartierGreen_section_eventuallyEq :
    G =ᶠ[𝓝 ξ] fun z => ‖E z t‖ *
      complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected q W i a hW r t z := by
  obtain ⟨_, _, hf, hu⟩ := complexFibrePrincipalChart_point_ideal_factor
    C σ hSmooth q W i a hW r ξ hξ t hker
  exact chartCartierGreen_section_eventuallyEq
    (complexFibreCartierGreen_chart_eventuallyEq C σ hSmooth P A hConnected q W i a hW r hξ)
    hf hu

/-- The actual Green/Cartier quotient is this explicit coefficient off the pole. -/
theorem complexFibreCartierGreen_ratio_eventuallyEq :
    (fun z => G z / ‖E z t‖) =ᶠ[𝓝[≠] ξ]
      complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected q W i a hW r t := by
  obtain ⟨_, _, hf, _⟩ := complexFibrePrincipalChart_point_ideal_factor
    C σ hSmooth q W i a hW r ξ hξ t hker
  exact chartCartierGreen_ratio_eventuallyEq
    (complexFibreCartierGreen_chart_eventuallyEq C σ hSmooth P A hConnected q W i a hW r hξ) hf

theorem complexFibreCartierGreen_square_ratio_eventuallyEq :
    (fun z => G z ^ 2 / Complex.normSq (E z t)) =ᶠ[𝓝[≠] ξ]
      complexFibreCartierGreenWeight C σ hSmooth P A hConnected q W i a hW r t := by
  obtain ⟨_, _, hf, _⟩ := complexFibrePrincipalChart_point_ideal_factor
    C σ hSmooth q W i a hW r ξ hξ t hker
  exact chartCartierGreen_square_ratio_eventuallyEq
    (complexFibreCartierGreen_chart_eventuallyEq C σ hSmooth P A hConnected q W i a hW r hξ) hf

/-- An actual open neighborhood carries both positive smooth coefficients,
including at the original pole. The neighborhood is constructed from the
proved analytic divided difference and the actual principal chart target. -/
theorem complexFibreCartierGreen_positive_smooth_near_pole :
    ∃ S : Set ℂ, IsOpen S ∧ ξ ∈ S ∧ S ⊆ (ψ).target ∧
      ContDiffOn ℝ ∞
        (complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected q W i a hW r t) S ∧
      ContDiffOn ℝ ∞
        (complexFibreCartierGreenWeight C σ hSmooth P A hConnected q W i a hW r t) S ∧
      (∀ z ∈ S, 0 < complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected q W i a hW r t z) ∧
      (∀ z ∈ S, 0 < complexFibreCartierGreenWeight C σ hSmooth P A hConnected q W i a hW r t z) := by
  obtain ⟨hu, _, _, hne⟩ := complexFibrePrincipalChart_point_ideal_factor
    C σ hSmooth q W i a hW r ξ hξ t hker
  have hh : {z : ℂ | z ∈ (ψ).target ∧
      AnalyticAt ℂ (dslope (fun w => E w t) ξ) z ∧ dslope (fun w => E w t) ξ z ≠ 0} ∈ 𝓝 ξ := by
    filter_upwards [(ψ).open_target.mem_nhds hξ, hu.eventually_analyticAt, hne]
      with z hz haz hnz
    exact ⟨hz, haz, hnz⟩
  obtain ⟨S, hS, ho, hp⟩ := mem_nhds_iff.mp hh
  refine ⟨S, ho, hp, fun z hz => (hS hz).1, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact (chartCartierGreenNormCoefficient_contDiffAt
      (complexFibreCartierGreen_regularPart_contDiffAt C σ hSmooth P A hConnected q W i a hW r z (hS hz).1)
      (hS hz).2.1 (hS hz).2.2).contDiffWithinAt
  · intro z hz
    exact (chartCartierGreenWeight_contDiffAt
      (complexFibreCartierGreen_regularPart_contDiffAt C σ hSmooth P A hConnected q W i a hW r z (hS hz).1)
      (hS hz).2.1 (hS hz).2.2).contDiffWithinAt
  · intro z hz
    exact chartCartierGreenNormCoefficient_pos (hS hz).2.2
  · intro z hz
    exact chartCartierGreenWeight_pos (hS hz).2.2

/-- The exact norm ratio limit, with the original section derivative in its denominator. -/
theorem complexFibreCartierGreen_ratio_limit :
    Tendsto (fun z => G z / ‖E z t‖) (𝓝[≠] ξ)
      (𝓝 (Real.exp (-((complexFibreLogRegularPart C σ hSmooth P A hConnected q).val q).re) /
        ‖deriv (fun z => E z t) ξ‖)) := by
  rw [← complexFibreCartierGreenNormCoefficient_pole C σ hSmooth P A hConnected q W i a hW r t]
  obtain ⟨hu, hn, hf, _⟩ := complexFibrePrincipalChart_point_ideal_factor
    C σ hSmooth q W i a hW r ξ hξ t hker
  exact chartCartierGreen_ratio_limit
    (complexFibreCartierGreen_chart_eventuallyEq C σ hSmooth P A hConnected q W i a hW r hξ)
    hf (complexFibreCartierGreen_regularPart_contDiffAt C σ hSmooth P A hConnected q W i a hW r ξ hξ) hu hn

theorem complexFibreCartierGreen_square_ratio_limit :
    Tendsto (fun z => G z ^ 2 / Complex.normSq (E z t)) (𝓝[≠] ξ)
      (𝓝 (Real.exp (-(2 * ((complexFibreLogRegularPart C σ hSmooth P A hConnected q).val q).re)) /
        Complex.normSq (deriv (fun z => E z t) ξ))) := by
  rw [← complexFibreCartierGreenWeight_pole C σ hSmooth P A hConnected q W i a hW r t]
  obtain ⟨hu, hn, hf, _⟩ := complexFibrePrincipalChart_point_ideal_factor
    C σ hSmooth q W i a hW r ξ hξ t hker
  exact chartCartierGreen_square_ratio_limit
    (complexFibreCartierGreen_chart_eventuallyEq C σ hSmooth P A hConnected q W i a hW r hξ)
    hf (complexFibreCartierGreen_regularPart_contDiffAt C σ hSmooth P A hConnected q W i a hW r ξ hξ) hu hn

theorem complexFibreCartierGreen_pole_coefficients_positive :
    0 < complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected q W i a hW r t ξ ∧
      0 < complexFibreCartierGreenWeight C σ hSmooth P A hConnected q W i a hW r t ξ := by
  obtain ⟨_, hn, _, _⟩ := complexFibrePrincipalChart_point_ideal_factor
    C σ hSmooth q W i a hW r ξ hξ t hker
  exact ⟨chartCartierGreenNormCoefficient_pos hn, chartCartierGreenWeight_pos hn⟩

end ArithCoh.Archimedean
