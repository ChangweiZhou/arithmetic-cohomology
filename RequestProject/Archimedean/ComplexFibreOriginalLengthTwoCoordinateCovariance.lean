import RequestProject.Archimedean.ComplexFibreOriginalLengthTwoNormalForm
import RequestProject.Archimedean.ComplexFibreOriginalTwoPointJetDegeneration
import Mathlib.LinearAlgebra.Prod
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Coordinate covariance of the ACTUAL original length-two quotient

An original regular section y of the genuine affine complex fibre with
dy/dz nonzero at z supplies another local holomorphic parameter.
For original sections s, define its normalized second coordinate by

  c_y(s;z,w) = dslope(E(s),z,w) / dslope(E(y),z,w).

At collision this is the genuine ratio of Kähler derivatives,
not a freely chosen formal tangent parameter. The denominator is
analytic and nonzero throughout a produced neighborhood of z.

The section-level normalized quotient has a geometric determinant
  Delta_y(s,t;z,w) = Delta_z(s,t;z,w) / dslope(E(y),z,w),
where Delta_z is the ACTUAL first-jet/two-point determinant constructed
upstream. For two original regular coordinates y1,y2, the ratio is
the literal derivative/divided-difference transition; it is NOT an
assumed metric gluing axiom. Its value at collision is the true
derivative ratio dy2/dy1.

These are ORIGINAL affine sheaf sections, so the formula is ready
for transport to common affine refinements. Global chart-overlap
transport and determinant-of-cohomology naturality remain separate.

No compilation or new branch.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ) (W : (complexFibre C σ).Opens)
  (i : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
  (a : ComplexFibreChartSectionRing C σ hSmooth p)
  (hW : W = (complexFibre C σ).basicOpen a)
  (r : ComplexFibreAffinePoint C σ W)
  (z : ℂ)
  (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)

local instance originalLengthTwoChartChangeAlgebra :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

/-- Genuine original section's divided difference, used as its
transition Jacobian with respect to the retained original chart. -/
def complexFibreOriginalSectionDSlope
    (y : ComplexFibreOpenSectionRing C σ W) (w : ℂ) : ℂ :=
  dslope (fun v => complexFibrePrincipalChartEvaluationAlgHom
      C σ hSmooth p W i a hW r v y) z w

/-- A regular original section with nonzero Kähler derivative at z
supplies a nonzero divided-difference Jacobian on a produced original
chart neighborhood, INCLUDING the diagonal point. -/
theorem complexFibreOriginalSectionDSlope_near_diagonal
    (y : ComplexFibreOpenSectionRing C σ W)
    (hy : complexFibrePrincipalChartDerivativeLinear
      C σ hSmooth p W i a hW r z hz y ≠ 0) :
    ∃ S : Set ℂ, IsOpen S ∧ z ∈ S ∧
      S ⊆ (complexFibrePrincipalChart
        C σ hSmooth p W i a hW r).target ∧
      ∀ w ∈ S, complexFibreOriginalSectionDSlope
        C σ hSmooth p W i a hW r z y w ≠ 0 := by
  let E := complexFibrePrincipalChartEvaluationAlgHom
    C σ hSmooth p W i a hW r
  have ha : AnalyticAt ℂ (dslope (fun w => E w y) z) z := by
    obtain ⟨series, hseries⟩ :=
      (complexFibrePrincipalChartEvaluationAlgHom_analytic
        C σ hSmooth p W i a hW r y z hz)
    exact ⟨series.fslope, hseries.has_fpower_series_dslope_fslope⟩
  have hzero : dslope (fun w => E w y) z z ≠ 0 := by
    simpa only [dslope_same] using hy
  have hn :
      {w : ℂ | w ∈ (complexFibrePrincipalChart
          C σ hSmooth p W i a hW r).target ∧
          dslope (fun v => E v y) z w ≠ 0} ∈ 𝓝 z :=
    Filter.inter_mem
      ((complexFibrePrincipalChart
        C σ hSmooth p W i a hW r).open_target.mem_nhds hz)
      (ha.continuousAt.eventually_ne hzero)
  obtain ⟨S,hS,hOpen,hzS⟩ := mem_nhds_iff.mp hn
  refine ⟨S,hOpen,hzS,?_,?_⟩
  · exact fun w hw => (hS hw).1
  · intro w hw
    exact (hS hw).2

/-- Actual normalizing coordinate change of the original first/second
insertion pair. The scalar Jacobian is computed from the original
section y, not from a formal transition object. -/
noncomputable def complexFibreOriginalLengthTwoReparametrizedEvaluation
    (y : ComplexFibreOpenSectionRing C σ W) (w : ℂ)
    (hy : complexFibreOriginalSectionDSlope
      C σ hSmooth p W i a hW r z y w ≠ 0) :
    ComplexFibreOpenSectionRing C σ W →ₗ[ℂ] ℂ × ℂ :=
  let T := complexFibreOriginalLengthTwoEvaluation
    C σ hSmooth p W i a hW r z w hz
  let D := complexFibreOriginalSectionDSlope
    C σ hSmooth p W i a hW r z y w
  LinearMap.prod
    ((LinearMap.fst ℂ ℂ ℂ).comp T)
    (D⁻¹ • ((LinearMap.snd ℂ ℂ ℂ).comp T))

theorem complexFibreOriginalLengthTwoReparametrizedEvaluation_apply
    (y s : ComplexFibreOpenSectionRing C σ W) (w : ℂ)
    (hy : complexFibreOriginalSectionDSlope
      C σ hSmooth p W i a hW r z y w ≠ 0) :
    complexFibreOriginalLengthTwoReparametrizedEvaluation
      C σ hSmooth p W i a hW r z hz y w hy s =
    (complexFibrePrincipalChartEvaluationAlgHom
      C σ hSmooth p W i a hW r z s,
     complexFibreOriginalSectionDSlope
       C σ hSmooth p W i a hW r z s w /
     complexFibreOriginalSectionDSlope
       C σ hSmooth p W i a hW r z y w) := by
  simp only [complexFibreOriginalLengthTwoReparametrizedEvaluation,
    LinearMap.prod_apply, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, LinearMap.smul_apply,
    complexFibreOriginalLengthTwoEvaluation_apply,
    complexFibreOriginalSectionDSlope, smul_eq_mul]
  rw [div_eq_mul_inv, mul_comm]

/-- Changing the actual normalizing original coordinate leaves the
kernel of the true two-point quotient UNCHANGED. This means the
same original section-ideal quotient, not an auxiliary new vector space. -/
theorem complexFibreOriginalLengthTwoReparametrized_kernel
    (y : ComplexFibreOpenSectionRing C σ W) (w : ℂ)
    (hy : complexFibreOriginalSectionDSlope
      C σ hSmooth p W i a hW r z y w ≠ 0) :
    (complexFibreOriginalLengthTwoReparametrizedEvaluation
      C σ hSmooth p W i a hW r z hz y w hy).ker =
    (complexFibreOriginalLengthTwoEvaluation
      C σ hSmooth p W i a hW r z w hz).ker := by
  ext s
  rw [LinearMap.mem_ker, LinearMap.mem_ker,
    complexFibreOriginalLengthTwoReparametrizedEvaluation_apply,
    complexFibreOriginalLengthTwoEvaluation_apply]
  constructor
  · intro hs
    apply Prod.ext
    · exact congrArg Prod.fst hs
    · have h := congrArg Prod.snd hs
      exact (div_eq_zero_iff).mp h |>.resolve_right hy
  · intro hs
    have h1 := congrArg Prod.fst hs
    have h2 := congrArg Prod.snd hs
    exact Prod.ext h1 (by simp [h2])

/-- The same ORIGINAL doubled-point quotient is surjectively presented
in any noncritical original regular coordinate y. The surjectivity
proof uses the existing actual (1,x) basis, not a new assumed frame. -/
theorem complexFibreOriginalLengthTwoReparametrized_surjective
    (y : ComplexFibreOpenSectionRing C σ W) (w : ℂ)
    (hw : w ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
    (hy : complexFibreOriginalSectionDSlope
      C σ hSmooth p W i a hW r z y w ≠ 0) :
    Function.Surjective
      (complexFibreOriginalLengthTwoReparametrizedEvaluation
        C σ hSmooth p W i a hW r z hz y w hy) := by
  intro v
  let D := complexFibreOriginalSectionDSlope
    C σ hSmooth p W i a hW r z y w
  obtain ⟨s, hs⟩ :=
    complexFibreOriginalLengthTwoEvaluation_surjective_coordinate
      C σ hSmooth p W i a hW r z w hz hw
      (v.1,v.2*D)
  refine ⟨s, ?_⟩
  rw [complexFibreOriginalLengthTwoReparametrizedEvaluation_apply]
  have h0 := congrArg Prod.fst hs
  have h1 := congrArg Prod.snd hs
  rw [complexFibreOriginalLengthTwoEvaluation_apply] at h0 h1
  apply Prod.ext
  · exact h0
  · change complexFibreOriginalSectionDSlope
       C σ hSmooth p W i a hW r z s w / D = v.2
    rw [show complexFibreOriginalSectionDSlope
      C σ hSmooth p W i a hW r z s w = v.2*D from h1]
    exact mul_div_cancel_right₀ v.2 hy

/-- Geometric two-point determinant normalized by an arbitrary
original regular section y. It remains defined at collision
provided the original Kähler derivative y'(z) is nonzero. -/
def complexFibreOriginalLengthTwoReparametrizedDet
    (y s t : ComplexFibreOpenSectionRing C σ W) (w : ℂ)
    (hy : complexFibreOriginalSectionDSlope
      C σ hSmooth p W i a hW r z y w ≠ 0) : ℂ :=
  let T := complexFibreOriginalLengthTwoReparametrizedEvaluation
    C σ hSmooth p W i a hW r z hz y w hy
  (T s).1 * (T t).2 - (T t).1 * (T s).2

/-- The true original determinant changes by the inverse actual
divided-difference Jacobian. In particular the diagonal factor is
the inverse original differential y'(z), not a free normalization. -/
theorem complexFibreOriginalLengthTwoReparametrizedDet_eq
    (y s t : ComplexFibreOpenSectionRing C σ W) (w : ℂ)
    (hy : complexFibreOriginalSectionDSlope
      C σ hSmooth p W i a hW r z y w ≠ 0) :
    complexFibreOriginalLengthTwoReparametrizedDet
      C σ hSmooth p W i a hW r z hz y s t w hy =
      complexFibreOriginalTwoPointNormalizedDet
        C σ hSmooth p W i a hW r z w s t /
      complexFibreOriginalSectionDSlope
        C σ hSmooth p W i a hW r z y w := by
  rw [complexFibreOriginalLengthTwoReparametrizedDet,
    complexFibreOriginalLengthTwoReparametrizedEvaluation_apply,
    complexFibreOriginalLengthTwoReparametrizedEvaluation_apply]
  unfold complexFibreOriginalTwoPointNormalizedDet
  ring

/-- Exact transition identity between TWO actual original regular
parameters, with no assumed quotient isometry or determinant line map. -/
theorem complexFibreOriginalLengthTwoReparametrizedDet_transition
    (y1 y2 s t : ComplexFibreOpenSectionRing C σ W) (w : ℂ)
    (h1 : complexFibreOriginalSectionDSlope
      C σ hSmooth p W i a hW r z y1 w ≠ 0)
    (h2 : complexFibreOriginalSectionDSlope
      C σ hSmooth p W i a hW r z y2 w ≠ 0) :
    complexFibreOriginalSectionDSlope
        C σ hSmooth p W i a hW r z y1 w *
      complexFibreOriginalLengthTwoReparametrizedDet
        C σ hSmooth p W i a hW r z hz y1 s t w h1 =
    complexFibreOriginalSectionDSlope
        C σ hSmooth p W i a hW r z y2 w *
      complexFibreOriginalLengthTwoReparametrizedDet
        C σ hSmooth p W i a hW r z hz y2 s t w h2 := by
  rw [complexFibreOriginalLengthTwoReparametrizedDet_eq,
    complexFibreOriginalLengthTwoReparametrizedDet_eq,
    mul_div_cancel₀ _ h1, mul_div_cancel₀ _ h2]

/-- The exact diagonal transition is the original ratio of Kähler
derivatives, for actual affine scheme sections. -/
theorem complexFibreOriginalLengthTwoReparametrizedDet_at_diagonal
    (y s t : ComplexFibreOpenSectionRing C σ W)
    (hy : complexFibrePrincipalChartDerivativeLinear
      C σ hSmooth p W i a hW r z hz y ≠ 0) :
    complexFibreOriginalLengthTwoReparametrizedDet
      C σ hSmooth p W i a hW r z hz y s t z
      (by simpa only [complexFibreOriginalSectionDSlope,
          dslope_same] using hy) =
      complexFibrePrincipalOriginalFirstJetDet
        C σ hSmooth p W i a hW r z hz s t /
      complexFibrePrincipalChartDerivativeLinear
        C σ hSmooth p W i a hW r z hz y := by
  rw [complexFibreOriginalLengthTwoReparametrizedDet_eq,
    complexFibreOriginalTwoPointNormalizedDet_diagonal]
  simp only [complexFibreOriginalSectionDSlope, dslope_same]

end ArithCoh.Archimedean
