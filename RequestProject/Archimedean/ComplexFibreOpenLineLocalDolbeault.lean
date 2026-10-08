module

public import RequestProject.Archimedean.ComplexFibreOpenLineDbar
public import RequestProject.Archimedean.ChartLocalDolbeaultSolvability

/-!
# Local solvability on arbitrary actual analytic opens

A supplied actual smooth line-valued one-form determines its own smooth
coefficient by evaluating a representative at `1`. The scalar Cauchy theorem
solves that coefficient on a positive ball in an actual restricted chart.
The inverse image of that ball is an analytic neighborhood, on which the
potential is transported into every frame by the genuine transition weights.
The actual cocycle proves descent, and frame covariance proves the equality
of actual continuous real-linear one-forms.

This is local surjectivity of the actual open-set differential. It makes no
global surjectivity or cohomology-comparison assertion.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Filter TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open Set Metric
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance openLineLocalDolbeaultPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- Anti-complex linearity reconstructs the actual restricted form from its
value at the actual tangent vector `1`. -/
theorem complexFibreOpenLine01_reconstruct
    (Ω : ComplexFibreAnalyticOpen C σ)
    (α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L Ω)
    (i : ComplexFibreLineFrameChartIndex C σ L)
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).target}) :
    α.val i z = α.val i z 1 • dbarz := by
  ext1 v
  change α.val i z v = α.val i z 1 * star v
  calc
    α.val i z v = star v * α.val i z 1 := by
      simpa only [mul_one] using α.property.2.1 i z v 1
    _ = α.val i z 1 * star v := mul_comm _ _

/-- Smoothness of the scalar coefficient follows from the input's actual
form representative, rather than being supplied as additional data. -/
theorem complexFibreOpenLine01_exists_smoothCoefficient
    (Ω : ComplexFibreAnalyticOpen C σ)
    (α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L Ω)
    (i : ComplexFibreLineFrameChartIndex C σ L) :
    ∃ a : ℂ → ℂ,
      ContDiffOn ℝ ∞ a (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).target ∧
        ∀ z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).target},
          a z.val = α.val i z 1 := by
  rcases α.property.1 i with ⟨F, hF, hFα⟩
  refine ⟨fun z => F z 1, hF.clm_apply contDiffOn_const, ?_⟩
  intro z
  exact congrArg (fun A : ℂ →L[ℝ] ℂ => A 1) (hFα z)

/-- The scalar local solution is obtained inside the chart target restricted
to the given arbitrary analytic open, with equality of actual form values. -/
theorem complexFibreOpenLine01_exists_frameLocalPotential
    (Ω : ComplexFibreAnalyticOpen C σ)
    (α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L Ω)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ)
    (hz : z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).target) :
    ∃ r > 0,
      ∃ hball : ball z r ⊆ (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).target,
        ∃ u : ℂ → ℂ, ContDiff ℝ ∞ u ∧
          ∀ w (hw : w ∈ ball z r), localDbarForm u w = α.val i ⟨w, hball hw⟩ := by
  obtain ⟨a, ha, haα⟩ :=
    complexFibreOpenLine01_exists_smoothCoefficient C σ hSmooth L Ω α i
  obtain ⟨r, hr, hball, u, hu, hdu⟩ :=
    exists_contDiff_localDbar_eqOn_ball
      (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).open_target hz ha
  refine ⟨r, hr, hball, u, hu, ?_⟩
  intro w hw
  rw [complexFibreOpenLine01_reconstruct C σ hSmooth L Ω α i ⟨w, hball hw⟩]
  change localDbar u w • dbarz = _
  rw [hdu hw, haα ⟨w, hball hw⟩]

/-- A scalar function in one actual frame defines a genuine smooth descent
section on any analytic open contained in that frame-chart's physical source.
Its coefficient in frame `j` is literally `g_ji * (u ∘ T_ji)`. -/
def complexFibreOpenLineZeroFromFrame
    (V : ComplexFibreAnalyticOpen C σ) (i : ComplexFibreLineFrameChartIndex C σ L)
    (hV : (V : Set _) ⊆ (complexFibreLineFrameChart C σ hSmooth L i).source)
    (u : ℂ → ℂ) (hu : ContDiff ℝ ∞ u) :
    complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L V := by
  let φ := complexFibreLineFrameChart C σ hSmooth L
  let ψ := complexFibreOpenLineFrameChart C σ hSmooth L V
  let g := complexFibreLineFrameCoefficient C σ hSmooth L
  let F : ∀ j : ComplexFibreLineFrameChartIndex C σ L, ℂ → ℂ :=
    fun j z => g j i z * u (((φ j).symm.trans (φ i)) z)
  refine ⟨fun j z => F j z.val, ?_, ?_⟩
  · intro j
    refine ⟨F j, ?_, fun _ => rfl⟩
    intro z hz
    have hzji : z ∈ ((φ j).symm.trans (φ i)).source := ⟨hz.1, hV hz.2⟩
    have hg : ContDiffAt ℝ ∞ (g j i) z :=
      (((complexFibreLineFrameCoefficient_analyticOnNhd C σ hSmooth L j i)
        z hzji).restrictScalars (𝕜 := ℝ)).contDiffAt
    have hT : ContDiffAt ℝ ∞ ((φ j).symm.trans (φ i) : ℂ → ℂ) z :=
      (((complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth L j i)
        z hzji).restrictScalars (𝕜 := ℝ)).contDiffAt
    exact (hg.mul (hu.contDiffAt.comp z hT)).contDiffWithinAt
  · intro j k z hz
    have hjk : z ∈ ((φ j).symm.trans (φ k)).source := ⟨hz.1.1, hz.2.1⟩
    have hi : (φ j).symm z ∈ (φ i).source := hV hz.1.2
    have hc := complexFibreLineFrameCoefficient_comp_transport C σ hSmooth L j k i z hjk hi
    change g j i z * u ((φ i) ((φ j).symm z)) =
      g j k z * (g k i ((φ k) ((φ j).symm z)) *
        u ((φ i) ((φ k).symm ((φ k) ((φ j).symm z)))))
    have hinv : (φ k).symm ((φ k) ((φ j).symm z)) = (φ j).symm z :=
      (φ k).left_inv hjk.2
    rw [hinv, ← mul_assoc]
    exact congrArg (fun a : ℂ => a * u ((φ i) ((φ j).symm z))) hc.symm

/-- The transported section's actual dbar is the frame-weighted pullback
of the scalar potential's actual dbar form at every actual target point. -/
theorem complexFibreOpenLineZeroFromFrame_dbar_apply
    (V : ComplexFibreAnalyticOpen C σ) (i : ComplexFibreLineFrameChartIndex C σ L)
    (hV : (V : Set _) ⊆ (complexFibreLineFrameChart C σ hSmooth L i).source)
    (u : ℂ → ℂ) (hu : ContDiff ℝ ∞ u)
    (j : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ)
    (hz : z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L V j).target) :
    let φ := complexFibreLineFrameChart C σ hSmooth L
    let T := (φ j).symm.trans (φ i)
    (complexFibreOpenLineDbar C σ hSmooth L V
      (complexFibreOpenLineZeroFromFrame C σ hSmooth L V i hV u hu)).val j ⟨z, hz⟩ =
        complexFibreLineFrameCoefficient C σ hSmooth L j i z •
          (localDbarForm u (T z)).comp (fderiv ℝ T z) := by
  dsimp only
  let φ := complexFibreLineFrameChart C σ hSmooth L
  let T := (φ j).symm.trans (φ i)
  let g := complexFibreLineFrameCoefficient C σ hSmooth L j i
  have hzji : z ∈ T.source := ⟨hz.1, hV hz.2⟩
  rw [complexFibreOpenLineDbar_apply_of_representative C σ hSmooth L V
    (complexFibreOpenLineZeroFromFrame C σ hSmooth L V i hV u hu) j
    (fun w => g w * u (T w)) z (fun _ => rfl) hz]
  exact localDbarForm_frame_covariance Filter.EventuallyEq.rfl
    (hu.differentiable (by simp) (T z))
    (((complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth L j i)
      z hzji).differentiableAt.hasDerivAt)
    (((complexFibreLineFrameCoefficient_analyticOnNhd C σ hSmooth L j i)
      z hzji).differentiableAt.hasDerivAt)

/-- Agreement with the form in one frame implies agreement in every frame,
using the supplied form's genuine weighted pullback law. -/
theorem complexFibreOpenLineZeroFromFrame_dbar_eq
    (V : ComplexFibreAnalyticOpen C σ) (i : ComplexFibreLineFrameChartIndex C σ L)
    (hV : (V : Set _) ⊆ (complexFibreLineFrameChart C σ hSmooth L i).source)
    (u : ℂ → ℂ) (hu : ContDiff ℝ ∞ u)
    (α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L V)
    (hpot : ∀ z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L V i).target},
      localDbarForm u z.val = α.val i z) :
    complexFibreOpenLineDbar C σ hSmooth L V
      (complexFibreOpenLineZeroFromFrame C σ hSmooth L V i hV u hu) = α := by
  apply Subtype.ext
  funext j z
  let ψ := complexFibreOpenLineFrameChart C σ hSmooth L V
  have hi : (ψ j).symm z.val ∈ (ψ i).source := ⟨hV z.property.2, z.property.2⟩
  have hji : z.val ∈ ((ψ j).symm.trans (ψ i)).source := ⟨z.property, hi⟩
  rw [complexFibreOpenLineZeroFromFrame_dbar_apply C σ hSmooth L V i hV u hu j z.val z.property]
  change complexFibreLineFrameCoefficient C σ hSmooth L j i z.val •
    (localDbarForm u (((ψ j).symm.trans (ψ i)) z.val)).comp
      (fderiv ℝ ((ψ j).symm.trans (ψ i)) z.val) = α.val j z
  rw [hpot ⟨((ψ j).symm.trans (ψ i)) z.val, (ψ i).map_source hi⟩]
  exact (α.property.2.2 j i z.val hji).symm

/-- The genuine line differential is locally surjective on every analytic
open. The neighborhood and potential are constructed from the actual form;
no local lifting, smoothness, transition, or solver hypothesis is added. -/
theorem complexFibreOpenLineDbar_locally_surjective
    (hL : LocallyRankOne L) (Ω : ComplexFibreAnalyticOpen C σ)
    (p : ComplexRationalPoint C σ) (hp : p ∈ Ω)
    (α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L Ω) :
    ∃ (V : ComplexFibreAnalyticOpen C σ) (hVΩ : V ≤ Ω), p ∈ V ∧
      ∃ β : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L V,
        complexFibreOpenLineDbar C σ hSmooth L V β =
          complexFibreOpenLineOneRestrict C σ hSmooth L hVΩ α := by
  obtain ⟨i, hicenter, hpi⟩ := complexFibreLineFrameChart_exists_at C σ hSmooth L hL p
  let φ := complexFibreLineFrameChart C σ hSmooth L i
  let ψ := complexFibreOpenLineFrameChart C σ hSmooth L Ω i
  have hpψ : p ∈ ψ.source := ⟨hpi, hp⟩
  have hcenter : ψ p = 0 := by
    change φ p = 0
    rw [← hicenter]
    exact complexFibreLineFrameChart_center C σ hSmooth L i
  have hzero : (0 : ℂ) ∈ ψ.target := by
    rw [← hcenter]
    exact ψ.map_source hpψ
  obtain ⟨r, hr, hball, u, hu, hdu⟩ :=
    complexFibreOpenLine01_exists_frameLocalPotential C σ hSmooth L Ω α i 0 hzero
  let V : ComplexFibreAnalyticOpen C σ :=
    ⟨ψ.symm '' ball (0 : ℂ) r, ψ.isOpen_image_symm_of_subset_target isOpen_ball hball⟩
  have hVsource : (V : Set _) ⊆ ψ.source := by
    rintro q ⟨w, hw, rfl⟩
    exact ψ.map_target (hball hw)
  have hVΩ : V ≤ Ω := fun _ hq => (hVsource hq).2
  have hVi : (V : Set _) ⊆ φ.source := fun _ hq => (hVsource hq).1
  have hpV : p ∈ V := by
    refine ⟨0, mem_ball_self hr, ?_⟩
    rw [← hcenter]
    exact ψ.left_inv hpψ
  refine ⟨V, hVΩ, hpV, complexFibreOpenLineZeroFromFrame C σ hSmooth L V i hVi u hu, ?_⟩
  apply complexFibreOpenLineZeroFromFrame_dbar_eq C σ hSmooth L V i hVi u hu
  intro z
  have hzball : z.val ∈ ball (0 : ℂ) r := by
    rcases z.property.2 with ⟨w, hw, heq⟩
    have hwz : w = z.val := by
      calc
        w = φ (φ.symm w) := (φ.right_inv (hball hw).1).symm
        _ = φ (φ.symm z.val) := congrArg φ heq
        _ = z.val := φ.right_inv z.property.1
    exact hwz ▸ hw
  exact hdu z.val hzball

end ArithCoh.Archimedean
