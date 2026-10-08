module

public import RequestProject.Archimedean.ComplexFibreGradedLineDolbeault
public import RequestProject.Archimedean.ChartLocalDolbeaultSolvability

/-!
# Frame-local potentials for actual smooth line-valued one-forms

The input is the existing smooth line-valued one-form descent space on the
actual frame-subordinate chart cover. Its own smooth coefficient representative
is solved by the scalar local Dolbeault theorem. Reconstruction from evaluation
at `1` then gives equality of actual continuous real-linear one-forms on a
positive-radius ball lying in that chart's actual target.

The potential is a globally smooth scalar function used in the specified local
frame. These results do not assert that the local potentials descend to a
global line section, or that the global line differential is surjective.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open Set Metric
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

/-- Every actual smooth line-valued `(0,1)` form has a scalar potential in
the chosen frame near any coordinate in that frame-chart's target. The equality
is of actual continuous real-linear maps, with target membership retained. -/
theorem complexFibreLine01_exists_localPotential
    (form : complexFibreSmoothLineOneSubmodule C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target →
      ∃ r > 0,
        ∃ hball : ball z r ⊆ (complexFibreLineFrameChart C σ hSmooth L i).target,
          ∃ u : ℂ → ℂ, ContDiff ℝ ∞ u ∧
            ∀ w (hw : w ∈ ball z r),
              localDbarForm u w = form.val i ⟨w, hball hw⟩ := by
  letI := complexRationalPointTopology C σ
  intro hz
  have hrep := complexFibreLine01CoefficientRepresentative_spec C σ hSmooth L form i
  obtain ⟨r, hr, hball, u, hu, hdu⟩ :=
    exists_contDiff_localDbar_eqOn_ball
      (complexFibreLineFrameChart C σ hSmooth L i).open_target hz hrep.1
  refine ⟨r, hr, hball, u, hu, ?_⟩
  intro w hw
  rw [complexFibreLine01Coefficient_reconstruct C σ hSmooth L form i ⟨w, hball hw⟩]
  change localDbar u w • dbarz = _
  rw [hdu hw, hrep.2 ⟨w, hball hw⟩]

/-- Local rank one supplies an actual frame-chart centered at every genuine
complex point, and the given line-valued form has a potential on a positive
ball about its zero coordinate in that chart. -/
theorem complexFibreLine01_exists_localPotential_at_complexPoint
    (hL : LocallyRankOne L)
    (form : complexFibreSmoothLineOneSubmodule C σ hSmooth L)
    (p : ComplexRationalPoint C σ) :
    letI := complexRationalPointTopology C σ
    ∃ i : ComplexFibreLineFrameChartIndex C σ L,
      i.center = p ∧ ∃ r > 0,
        ∃ hball : ball (0 : ℂ) r ⊆ (complexFibreLineFrameChart C σ hSmooth L i).target,
          ∃ u : ℂ → ℂ, ContDiff ℝ ∞ u ∧
            ∀ w (hw : w ∈ ball (0 : ℂ) r),
              localDbarForm u w = form.val i ⟨w, hball hw⟩ := by
  letI := complexRationalPointTopology C σ
  obtain ⟨i, hi, _⟩ := complexFibreLineFrameChart_exists_at C σ hSmooth L hL p
  have hzero : (0 : ℂ) ∈ (complexFibreLineFrameChart C σ hSmooth L i).target := by
    rw [← complexFibreLineFrameChart_center C σ hSmooth L i]
    exact (complexFibreLineFrameChart C σ hSmooth L i).map_source
      (complexFibreLineFrameChart_mem_source C σ hSmooth L i)
  exact ⟨i, hi, complexFibreLine01_exists_localPotential C σ hSmooth L form i 0 hzero⟩

end ArithCoh.Archimedean
