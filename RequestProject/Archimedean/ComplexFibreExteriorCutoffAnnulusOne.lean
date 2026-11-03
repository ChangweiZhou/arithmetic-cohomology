module

public import RequestProject.Archimedean.ComplexFibreCompletedAnnularRealTraceLocality
public import RequestProject.Archimedean.ComplexFibreScalarDirichletExteriorRealization

set_option autoImplicit false

/-!
# Actual annulus on which the original exterior smoothing cutoff is one

We choose the circle whose trace will be compared STRICTLY OUTSIDE the
closed exterior threshold of the constructed cutoff. Then the entire
open annulus immediately inside that circle is already in the literal
closed exterior, so χ=1 there without compactness-of-boundary,
enlargement, or a boundary-zero-measure premise.

This geometric step permits comparing the completed minimizer trace
with the smooth harmonic exterior realization at a circle arbitrarily
close to the original constrained disk boundary.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance exteriorAnnulusTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- A literal open coordinate annulus inside a genuine compact frame
disk has open inverse-chart image on the original complex fibre. -/
theorem complexFibreOriginalOpenAnnulus_isOpen
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    IsOpen (complexFibreOriginalOpenAnnulus C σ hSmooth j a b) := by
  let φ := complexFibreLineFrameChart C σ hSmooth O j
  let U : Set ℂ := {z | Real.exp a < ‖z‖ ∧ ‖z‖ < Real.exp b}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hUt : U ⊆ φ.target := by
    intro z hz
    apply hBj
    exact (Metric.mem_closedBall).mpr (by
      simpa only [dist_zero_right] using hz.2.le)
  exact φ.isOpen_image_symm_of_subset_target hU hUt

/-- The annulus (a,b) with a>r is wholly in the ACTUAL exterior of
the disk of logarithmic radius r. This uses inverse-chart injectivity
on its genuine target; no global injectivity outside that target
is assumed or used. -/
theorem complexFibreOriginalOpenAnnulus_subset_closedExterior
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (r a b : ℝ) (hra : r < a) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    complexFibreOriginalOpenAnnulus C σ hSmooth j a b ⊆
      ((complexFibreLineFrameChart C σ hSmooth O j).symm ''
        Metric.ball (0 : ℂ) (Real.exp r))ᶜ := by
  let φ := complexFibreLineFrameChart C σ hSmooth O j
  let U : Set ℂ := {z | Real.exp a < ‖z‖ ∧ ‖z‖ < Real.exp b}
  have hUt : U ⊆ φ.target := by
    intro z hz
    apply hBj
    exact (Metric.mem_closedBall).mpr (by
      simpa only [dist_zero_right] using hz.2.le)
  have hBt : Metric.ball (0 : ℂ) (Real.exp r) ⊆ φ.target :=
    Metric.ball_subset_closedBall.trans
      ((Metric.closedBall_subset_closedBall
        (Real.exp_le_exp.mpr (hra.trans hab).le)).trans hBj)
  rintro p ⟨z, hz, rfl⟩ ⟨w, hw, heq⟩
  have hwz : w = z := φ.symm.injOn (hBt hw) (hUt hz) heq
  have hwr : ‖w‖ < Real.exp r := by
    simpa only [Metric.mem_ball, dist_zero_right] using hw
  have hzr : Real.exp r < ‖z‖ :=
    (Real.exp_lt_exp.mpr hra).trans hz.1
  rw [hwz] at hwr
  exact (not_lt_of_ge hzr.le) hwr

/-- The ACTUAL constructed exterior cutoff equals 1 throughout every
interior annulus lying strictly outside its closed-exterior threshold.
The premise is precisely the neighborhood-of-exterior property
provided by the original smooth realization theorem. -/
theorem complexFibreExteriorCutoff_one_on_openAnnulus
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (r a b : ℝ) (hra : r < a) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (χ : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hone : ∀ᶠ p in 𝓝ˢ
      ((complexFibreLineFrameChart C σ hSmooth O j).symm ''
        Metric.ball (0 : ℂ) (Real.exp r))ᶜ, χ.val p = 1) :
    ∀ p ∈ complexFibreOriginalOpenAnnulus C σ hSmooth j a b,
      χ.val p = 1 := by
  intro p hp
  exact hone.self_of_nhdsSet
    (complexFibreOriginalOpenAnnulus_subset_closedExterior
      C σ hSmooth j r a b hra hab hBj hp)

end ArithCoh.Archimedean
end
