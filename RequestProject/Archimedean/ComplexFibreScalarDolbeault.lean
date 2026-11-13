module

public import RequestProject.Archimedean.ComplexFibreWirtingerCovariance
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Scalar Dolbeault descent in the actual complex-fibre charts

A global scalar function is written in each fixed actual chart by composing
with that chart's inverse. On the full transition source, the first local
representative agrees near each point with the second representative composed
with the actual transition. Global real `MDifferentiable` therefore gives real
differentiability of every representative throughout its chart target.

The already proved actual-chart Wirtinger covariance then gives both the
conjugate-derivative coefficient law and real-linear pullback equality for the
literal `(0,1)` one-forms of this one global scalar function. Compatibility is
proved from these representatives; it is not assumed as additional data.

The topology and chart selection are exactly the existing ones. The geometric
hypothesis remains explicit smooth relative dimension one of `genericFibreMap`.
This is a compatible family of chart forms, not a global form bundle, a graded
current complex, or a global Dolbeault theorem.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The literal local representative of a global scalar function in a fixed
actual chart. Only its values on that chart's target have geometric meaning. -/
def complexFibreScalarInChart
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (f : ComplexRationalPoint C σ → ℂ) (p : ComplexRationalPoint C σ) : ℂ → ℂ := by
  letI := complexRationalPointTopology C σ
  exact f ∘ (complexFibreGlobalChartAt C σ hSmooth p).symm

/-- The two actual local representatives agree as germs on every point of the
full overlap. Openness of the genuine transition source is what permits
subsequent differentiation of this equality. -/
theorem complexFibreScalarInChart_transition_eventuallyEq
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (f : ComplexRationalPoint C σ → ℂ)
    (p q : ComplexRationalPoint C σ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    let T := (complexFibreGlobalChartAt C σ hSmooth p).symm.trans
      (complexFibreGlobalChartAt C σ hSmooth q)
    z ∈ T.source →
      complexFibreScalarInChart C σ hSmooth f p =ᶠ[𝓝 z]
        (complexFibreScalarInChart C σ hSmooth f q ∘ T) := by
  letI := complexRationalPointTopology C σ
  dsimp only
  let φp := complexFibreGlobalChartAt C σ hSmooth p
  let φq := complexFibreGlobalChartAt C σ hSmooth q
  let T := φp.symm.trans φq
  intro hz
  filter_upwards [T.open_source.mem_nhds hz] with w hw
  change w ∈ φp.target ∧ φp.symm w ∈ φq.source at hw
  change f (φp.symm w) = f (φq.symm (φq (φp.symm w)))
  exact congrArg f (φq.left_inv hw.2).symm

/-- Standard global real differentiability yields real differentiability of
the scalar representative throughout every actual chart target. The proof
uses the preferred chart at the represented point and the genuine analytic
transition, so it needs no additional real-manifold instance. -/
theorem complexFibreScalarInChart_differentiableAt
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (f : ComplexRationalPoint C σ → ℂ)
    (p : ComplexRationalPoint C σ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    letI := complexFibreChartedSpace C σ hSmooth
    MDifferentiable (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) f →
      z ∈ (complexFibreGlobalChartAt C σ hSmooth p).target →
      DifferentiableAt ℝ (complexFibreScalarInChart C σ hSmooth f p) z := by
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
  have hq := (hf q).differentiableWithinAt_writtenInExtChartAt
  change DifferentiableWithinAt ℝ (complexFibreScalarInChart C σ hSmooth f q)
    (Set.range (id : ℂ → ℂ)) (φq q) at hq
  have hq' : DifferentiableAt ℝ (complexFibreScalarInChart C σ hSmooth f q)
      (T z) := by
    simpa only [Set.range_id, differentiableWithinAt_univ] using hq
  have hT : DifferentiableAt ℝ (T : ℂ → ℂ) z :=
    (complexFibreGlobalChartAt_transition_hasDerivAt C σ hSmooth p q z hzT).complexToReal_fderiv.differentiableAt
  exact (hq'.comp z hT).congr_of_eventuallyEq
    (complexFibreScalarInChart_transition_eventuallyEq C σ hSmooth f p q z hzT)

/-- The actual scalar Dolbeault coefficient of a global real differentiable
function obeys the conjugate-derivative law on the full chart overlap. -/
theorem complexFibreScalarInChart_localDbar_overlap
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (f : ComplexRationalPoint C σ → ℂ)
    (p q : ComplexRationalPoint C σ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    letI := complexFibreChartedSpace C σ hSmooth
    let T := (complexFibreGlobalChartAt C σ hSmooth p).symm.trans
      (complexFibreGlobalChartAt C σ hSmooth q)
    MDifferentiable (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) f →
      z ∈ T.source →
      localDbar (complexFibreScalarInChart C σ hSmooth f p) z =
        localDbar (complexFibreScalarInChart C σ hSmooth f q) (T z) *
          star (deriv T z) := by
  letI := complexRationalPointTopology C σ
  letI := complexFibreChartedSpace C σ hSmooth
  dsimp only
  let φp := complexFibreGlobalChartAt C σ hSmooth p
  let φq := complexFibreGlobalChartAt C σ hSmooth q
  let T := φp.symm.trans φq
  intro hf hz
  have hzq : T z ∈ φq.target := φq.map_source hz.2
  have hq := complexFibreScalarInChart_differentiableAt C σ hSmooth f q (T z) hf hzq
  have heq := complexFibreScalarInChart_transition_eventuallyEq C σ hSmooth f p q z hz
  have hd : localDbar (complexFibreScalarInChart C σ hSmooth f p) z =
      localDbar (complexFibreScalarInChart C σ hSmooth f q ∘ T) z := by
    unfold localDbar
    rw [heq.fderiv_eq (𝕜 := ℝ)]
  exact hd.trans (complexFibreGlobalChartAt_transition_localDbar C σ hSmooth p q
    (complexFibreScalarInChart C σ hSmooth f q) z hz hq)

/-- The chartwise scalar Dolbeault family consists of the literal continuous
real-linear `(0,1)` forms of the actual local representatives. -/
def complexFibreScalarDbarForm
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (f : ComplexRationalPoint C σ → ℂ)
    (p : ComplexRationalPoint C σ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  localDbarForm (complexFibreScalarInChart C σ hSmooth f p) z

/-- Each member of the constructed family is anti-complex-linear in its
tangent argument, as an actual continuous real-linear one-form. -/
theorem complexFibreScalarDbarForm_antilinear
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (f : ComplexRationalPoint C σ → ℂ)
    (p : ComplexRationalPoint C σ) (z v : ℂ) :
    complexFibreScalarDbarForm C σ hSmooth f p z (Complex.I * v) =
      -Complex.I * complexFibreScalarDbarForm C σ hSmooth f p z v :=
  form01_antilinear (localDbar (complexFibreScalarInChart C σ hSmooth f p) z) v

/-- The constructed chart forms agree by actual real-linear pullback on
every full overlap. This derives compatibility from global real
differentiability and the checked actual-chart covariance theorem. -/
theorem complexFibreScalarDbarForm_overlap
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (f : ComplexRationalPoint C σ → ℂ)
    (p q : ComplexRationalPoint C σ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    letI := complexFibreChartedSpace C σ hSmooth
    let T := (complexFibreGlobalChartAt C σ hSmooth p).symm.trans
      (complexFibreGlobalChartAt C σ hSmooth q)
    MDifferentiable (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) f →
      z ∈ T.source →
      complexFibreScalarDbarForm C σ hSmooth f p z =
        (complexFibreScalarDbarForm C σ hSmooth f q (T z)).comp (fderiv ℝ T z) := by
  letI := complexRationalPointTopology C σ
  letI := complexFibreChartedSpace C σ hSmooth
  dsimp only
  let φp := complexFibreGlobalChartAt C σ hSmooth p
  let φq := complexFibreGlobalChartAt C σ hSmooth q
  let T := φp.symm.trans φq
  intro hf hz
  have hzq : T z ∈ φq.target := φq.map_source hz.2
  have hq := complexFibreScalarInChart_differentiableAt C σ hSmooth f q (T z) hf hzq
  have heq := complexFibreScalarInChart_transition_eventuallyEq C σ hSmooth f p q z hz
  have hd : localDbarForm (complexFibreScalarInChart C σ hSmooth f p) z =
      localDbarForm (complexFibreScalarInChart C σ hSmooth f q ∘ T) z := by
    unfold localDbarForm localDbar
    rw [heq.fderiv_eq (𝕜 := ℝ)]
  exact hd.trans (complexFibreGlobalChartAt_transition_localDbarForm C σ hSmooth p q
    (complexFibreScalarInChart C σ hSmooth f q) z hz hq)

end ArithCoh.Archimedean

