module

public import RequestProject.Archimedean.ComplexFibreScalarDolbeault
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth scalar Dolbeault families in the actual complex-fibre charts

A genuinely global real `ContMDiff` scalar has smooth representatives on every
actual chart target. The proof passes from its preferred chart at the represented
point through the already proved analytic transition. The literal real Fréchet
derivative then gives smooth Dolbeault coefficients and smooth continuous
real-linear `(0,1)` forms. Their coefficient and pullback overlap laws, and their
complex linearity in the scalar input, are derived.

All statements retain the exact existing topology, chart selection, and explicit
smooth-relative-dimension-one hypothesis. No global real-manifold instance is
assumed. This is a smooth compatible family endpoint: it does not yet construct
a topological space of global test sections, a form bundle, or a graded current
complex. It makes no scalar-current square-zero assertion.

-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Global real smoothness gives smoothness of the literal representative at
every point of every actual chart target, without an extra manifold instance. -/
theorem complexFibreScalarInChart_contDiffAt
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (f : ComplexRationalPoint C σ → ℂ)
    (p : ComplexRationalPoint C σ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    letI := complexFibreChartedSpace C σ hSmooth
    ContMDiff (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) ∞ f →
      z ∈ (complexFibreGlobalChartAt C σ hSmooth p).target →
      ContDiffAt ℝ ∞ (complexFibreScalarInChart C σ hSmooth f p) z := by
  letI := complexRationalPointTopology C σ
  letI := complexFibreChartedSpace C σ hSmooth
  intro hf hz
  let φp := complexFibreGlobalChartAt C σ hSmooth p
  let q := φp.symm z
  let φq := complexFibreGlobalChartAt C σ hSmooth q
  let T := φp.symm.trans φq
  have hzT : z ∈ T.source := by
    change z ∈ φp.target ∧ q ∈ φq.source
    exact ⟨hz, complexFibreGlobalChartAt_mem_source C σ hSmooth q⟩
  have hq := ((contMDiffAt_iff (I := modelWithCornersSelf ℝ ℂ)
    (I' := modelWithCornersSelf ℝ ℂ)).mp (hf q)).2
  change ContDiffWithinAt ℝ ∞ (complexFibreScalarInChart C σ hSmooth f q)
    (Set.range (id : ℂ → ℂ)) (φq q) at hq
  have hq' : ContDiffAt ℝ ∞ (complexFibreScalarInChart C σ hSmooth f q)
      (T z) := by
    simpa only [Set.range_id, contDiffWithinAt_univ] using hq
  have hT : ContDiffAt ℝ ∞ (T : ℂ → ℂ) z :=
    ((complexFibreGlobalChartAt_transition_analyticOnNhd C σ hSmooth p q)
      z hzT).contDiffAt.restrict_scalars ℝ
  exact (hq'.comp z hT).congr_of_eventuallyEq
    (complexFibreScalarInChart_transition_eventuallyEq C σ hSmooth f p q z hzT)

/-- The actual local Dolbeault coefficient of a globally smooth scalar is
smooth throughout its chart target. The derivative and coefficient are literal. -/
theorem complexFibreScalarInChart_localDbar_contDiffAt
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (f : ComplexRationalPoint C σ → ℂ)
    (p : ComplexRationalPoint C σ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    letI := complexFibreChartedSpace C σ hSmooth
    ContMDiff (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) ∞ f →
      z ∈ (complexFibreGlobalChartAt C σ hSmooth p).target →
      ContDiffAt ℝ ∞ (localDbar (complexFibreScalarInChart C σ hSmooth f p)) z := by
  letI := complexRationalPointTopology C σ
  letI := complexFibreChartedSpace C σ hSmooth
  intro hf hz
  have hD : ContDiffAt ℝ ∞
      (fderiv ℝ (complexFibreScalarInChart C σ hSmooth f p)) z :=
    (complexFibreScalarInChart_contDiffAt C σ hSmooth f p z hf hz).fderiv_right
      (m := ∞) (by simp)
  exact (dbarCoefficient.restrictScalars ℝ).contDiff.contDiffAt.comp z hD

/-- The actual continuous real-linear Dolbeault form depends smoothly on its
chart point, with the operator-space norm on the one-form values. -/
theorem complexFibreScalarDbarForm_contDiffAt
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (f : ComplexRationalPoint C σ → ℂ)
    (p : ComplexRationalPoint C σ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    letI := complexFibreChartedSpace C σ hSmooth
    ContMDiff (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) ∞ f →
      z ∈ (complexFibreGlobalChartAt C σ hSmooth p).target →
      ContDiffAt ℝ ∞ (complexFibreScalarDbarForm C σ hSmooth f p) z := by
  letI := complexRationalPointTopology C σ
  letI := complexFibreChartedSpace C σ hSmooth
  intro hf hz
  exact (complexFibreScalarInChart_localDbar_contDiffAt C σ hSmooth f p z hf hz).smul_const
    dbarz

/-- The derived coefficient is smooth on the whole actual chart target. -/
theorem complexFibreScalarInChart_localDbar_contDiffOn
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (f : ComplexRationalPoint C σ → ℂ) (p : ComplexRationalPoint C σ) :
    letI := complexRationalPointTopology C σ
    letI := complexFibreChartedSpace C σ hSmooth
    ContMDiff (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) ∞ f →
      ContDiffOn ℝ ∞ (localDbar (complexFibreScalarInChart C σ hSmooth f p))
        (complexFibreGlobalChartAt C σ hSmooth p).target := by
  letI := complexRationalPointTopology C σ
  letI := complexFibreChartedSpace C σ hSmooth
  intro hf z hz
  exact (complexFibreScalarInChart_localDbar_contDiffAt C σ hSmooth f p z hf hz).contDiffWithinAt

/-- The derived one-form family is smooth on the whole actual chart target. -/
theorem complexFibreScalarDbarForm_contDiffOn
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (f : ComplexRationalPoint C σ → ℂ) (p : ComplexRationalPoint C σ) :
    letI := complexRationalPointTopology C σ
    letI := complexFibreChartedSpace C σ hSmooth
    ContMDiff (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) ∞ f →
      ContDiffOn ℝ ∞ (complexFibreScalarDbarForm C σ hSmooth f p)
        (complexFibreGlobalChartAt C σ hSmooth p).target := by
  letI := complexRationalPointTopology C σ
  letI := complexFibreChartedSpace C σ hSmooth
  intro hf z hz
  exact (complexFibreScalarDbarForm_contDiffAt C σ hSmooth f p z hf hz).contDiffWithinAt

/-- Smoothness is the sole scalar regularity hypothesis for the exact
conjugate-derivative coefficient law on every full overlap. -/
theorem complexFibreScalarInChart_localDbar_smooth_overlap
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (f : ComplexRationalPoint C σ → ℂ)
    (p q : ComplexRationalPoint C σ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    letI := complexFibreChartedSpace C σ hSmooth
    let T := (complexFibreGlobalChartAt C σ hSmooth p).symm.trans
      (complexFibreGlobalChartAt C σ hSmooth q)
    ContMDiff (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) ∞ f →
      z ∈ T.source →
      localDbar (complexFibreScalarInChart C σ hSmooth f p) z =
        localDbar (complexFibreScalarInChart C σ hSmooth f q) (T z) *
          star (deriv T z) := by
  letI := complexRationalPointTopology C σ
  letI := complexFibreChartedSpace C σ hSmooth
  dsimp only
  intro hf hz
  exact complexFibreScalarInChart_localDbar_overlap C σ hSmooth f p q z
    (hf.mdifferentiable (by simp)) hz

/-- The smooth form family is compatible by literal real-linear pullback.
No overlap law is part of the caller's input. -/
theorem complexFibreScalarDbarForm_smooth_overlap
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (f : ComplexRationalPoint C σ → ℂ)
    (p q : ComplexRationalPoint C σ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    letI := complexFibreChartedSpace C σ hSmooth
    let T := (complexFibreGlobalChartAt C σ hSmooth p).symm.trans
      (complexFibreGlobalChartAt C σ hSmooth q)
    ContMDiff (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) ∞ f →
      z ∈ T.source →
      complexFibreScalarDbarForm C σ hSmooth f p z =
        (complexFibreScalarDbarForm C σ hSmooth f q (T z)).comp (fderiv ℝ T z) := by
  letI := complexRationalPointTopology C σ
  letI := complexFibreChartedSpace C σ hSmooth
  dsimp only
  intro hf hz
  exact complexFibreScalarDbarForm_overlap C σ hSmooth f p q z
    (hf.mdifferentiable (by simp)) hz

/-- Additivity of the actual smooth Dolbeault family follows from additivity
of the real Fréchet derivative and the literal complex-linear coefficient. -/
theorem complexFibreScalarDbarForm_add
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (f g : ComplexRationalPoint C σ → ℂ)
    (p : ComplexRationalPoint C σ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    letI := complexFibreChartedSpace C σ hSmooth
    ContMDiff (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) ∞ f →
      ContMDiff (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) ∞ g →
      z ∈ (complexFibreGlobalChartAt C σ hSmooth p).target →
      complexFibreScalarDbarForm C σ hSmooth (f + g) p z =
        complexFibreScalarDbarForm C σ hSmooth f p z +
          complexFibreScalarDbarForm C σ hSmooth g p z := by
  letI := complexRationalPointTopology C σ
  letI := complexFibreChartedSpace C σ hSmooth
  intro hf hg hz
  let F := complexFibreScalarInChart C σ hSmooth f p
  let G := complexFibreScalarInChart C σ hSmooth g p
  have hF : DifferentiableAt ℝ F z :=
    (complexFibreScalarInChart_contDiffAt C σ hSmooth f p z hf hz).differentiableAt (by simp)
  have hG : DifferentiableAt ℝ G z :=
    (complexFibreScalarInChart_contDiffAt C σ hSmooth g p z hg hz).differentiableAt (by simp)
  change form01 (dbarCoefficient (fderiv ℝ (F + G) z)) =
    form01 (dbarCoefficient (fderiv ℝ F z)) + form01 (dbarCoefficient (fderiv ℝ G z))
  rw [fderiv_add hF hG, map_add]
  exact add_smul _ _ dbarz

/-- Complex scalar linearity is derived even though the differentiability
notion and one-form tangent maps are real-linear. -/
theorem complexFibreScalarDbarForm_const_smul
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (a : ℂ) (f : ComplexRationalPoint C σ → ℂ)
    (p : ComplexRationalPoint C σ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    letI := complexFibreChartedSpace C σ hSmooth
    ContMDiff (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) ∞ f →
      z ∈ (complexFibreGlobalChartAt C σ hSmooth p).target →
      complexFibreScalarDbarForm C σ hSmooth (a • f) p z =
        a • complexFibreScalarDbarForm C σ hSmooth f p z := by
  letI := complexRationalPointTopology C σ
  letI := complexFibreChartedSpace C σ hSmooth
  intro hf hz
  let F := complexFibreScalarInChart C σ hSmooth f p
  have hF : DifferentiableAt ℝ F z :=
    (complexFibreScalarInChart_contDiffAt C σ hSmooth f p z hf hz).differentiableAt (by simp)
  change form01 (dbarCoefficient (fderiv ℝ (a • F) z)) =
    a • form01 (dbarCoefficient (fderiv ℝ F z))
  rw [fderiv_const_smul hF a, map_smul]
  exact mul_smul a _ dbarz

end ArithCoh.Archimedean

