import RequestProject.Archimedean.ComplexFibreOriginalLengthTwoEvaluation
import RequestProject.Archimedean.ComplexFibrePrincipalChartKaehlerEvaluation

/-!
# The original length-two family has an explicit geometric frame

For the genuine principal affine chart of the ORIGINAL smooth complex
curve, let x be its actual regular coordinate. The normalized length-two
evaluation (value, divided difference) satisfies
   T(z,w)(1) = (1,0),    T(z,w)(x) = (x(z),1)
for EVERY pair z,w in the genuine chart target, INCLUDING z=w.
At the collision, the coefficient 1 in the second formula follows
from the original Kähler-point derivative of x; off the diagonal it
follows from its original scheme-valued coordinate evaluation.

Therefore the images of original sections 1 and x form a determinant-one
basis of EVERY doubled-point quotient, with no chosen Cartier generator,
formal jet, free replacement, or cohomological dimension hypothesis.
A literal interpolation formula gives its inverse and surjectivity for all
pairs. This is a local finite-flat rank-two frame for the geometric
insertion quotient, not yet the global relative divisor sheaf/determinant.

Source-only, without Lean compilation or a new branch.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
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
  (z w : ℂ)
  (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
  (hw : w ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)

local instance originalLengthTwoBasisAlgebra :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

/-- Constant original section has EXACT normalized length-two
coordinates (1,0) at any two points including a collision. -/
theorem complexFibreOriginalLengthTwoEvaluation_one :
    complexFibreOriginalLengthTwoEvaluation
      C σ hSmooth p W i a hW r z w hz
      (1 : ComplexFibreOpenSectionRing C σ W) = (1,0) := by
  rw [complexFibreOriginalLengthTwoEvaluation_apply]
  let E := complexFibrePrincipalChartEvaluationAlgHom
    C σ hSmooth p W i a hW r
  have hconst :
      (fun v : ℂ => E v (1 : ComplexFibreOpenSectionRing C σ W)) =
        fun _ => (1 : ℂ) := by
    funext v
    exact map_one (E v)
  change (E z 1, dslope (fun v => E v (1 : ComplexFibreOpenSectionRing C σ W)) z w) =
    (1,0)
  rw [hconst, map_one]
  by_cases heq : w = z
  · subst w
    simp only [dslope_same]
    simp
  · rw [dslope_of_ne _ heq, slope_def_field]
    simp

/-- The original affine coordinate has derivative precisely one,
by the ALREADY CONSTRUCTED Kähler differential of its original sheaf.
No analytic coordinate normalization is supplied as a hypothesis. -/
theorem complexFibreOriginalPrincipalCoordinate_derivative :
    complexFibrePrincipalChartDerivativeLinear
      C σ hSmooth p W i a hW r z hz
      (complexFibreOriginalPrincipalCoordinate C σ hSmooth p W i a hW r) =
        (1 : ℂ) := by
  have h := complexFibrePrincipalChartKaehlerEvaluation_coordinate
    C σ hSmooth p W i a hW r z hz
  rw [complexFibrePrincipalChartKaehlerEvaluation_D] at h
  exact h

/-- TRUE divided difference of the original algebraic affine coordinate
equals 1 at EVERY pair of points, including the derivative at collision. -/
theorem complexFibreOriginalPrincipalCoordinate_dslope :
    dslope
      (fun v : ℂ => complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r v
        (complexFibreOriginalPrincipalCoordinate
          C σ hSmooth p W i a hW r)) z w = 1 := by
  by_cases heq : w = z
  · subst w
    rw [dslope_same]
    exact complexFibreOriginalPrincipalCoordinate_derivative
      C σ hSmooth p W i a hW r z hz
  · rw [dslope_of_ne _ heq, slope_def_field,
      complexFibreOriginalPrincipalCoordinate_evaluation
        C σ hSmooth p W i a hW r w hw,
      complexFibreOriginalPrincipalCoordinate_evaluation
        C σ hSmooth p W i a hW r z hz]
    have hc := sectionEvaluation (complexFibreMap C σ)
      (complexFibreChosenChart C σ hSmooth p).center
      (complexFibreChosenChart C σ hSmooth p).coordinate
    have heval :
        (w + hc) - (z + hc) = w-z := by ring
    rw [heval]
    exact div_self (sub_ne_zero.mpr heq)

/-- The TRUE original affine coordinate and the constant section
supply a determinant-one frame in the length-two geometric quotient. -/
theorem complexFibreOriginalLengthTwoEvaluation_coordinate :
    complexFibreOriginalLengthTwoEvaluation
      C σ hSmooth p W i a hW r z w hz
      (complexFibreOriginalPrincipalCoordinate C σ hSmooth p W i a hW r) =
    (complexFibrePrincipalChartEvaluationAlgHom
      C σ hSmooth p W i a hW r z
      (complexFibreOriginalPrincipalCoordinate C σ hSmooth p W i a hW r), 1) := by
  rw [complexFibreOriginalLengthTwoEvaluation_apply,
    complexFibreOriginalPrincipalCoordinate_dslope
      C σ hSmooth p W i a hW r z w hz hw]

/-- An explicit original section represents EVERY vector in the
true double-point quotient: b maps to the value, c to the divided
difference. No regular Cartier equation t or point-ideal generator
appears in this stronger surjectivity theorem. -/
theorem complexFibreOriginalLengthTwoEvaluation_surjective_coordinate :
    Function.Surjective
      (complexFibreOriginalLengthTwoEvaluation
        C σ hSmooth p W i a hW r z w hz) := by
  let T := complexFibreOriginalLengthTwoEvaluation
    C σ hSmooth p W i a hW r z w hz
  let x := complexFibreOriginalPrincipalCoordinate C σ hSmooth p W i a hW r
  let q := complexFibrePrincipalChartEvaluationAlgHom
    C σ hSmooth p W i a hW r z x
  have h1 : T (1 : ComplexFibreOpenSectionRing C σ W) = (1,0) :=
    complexFibreOriginalLengthTwoEvaluation_one
      C σ hSmooth p W i a hW r z w hz hw
  have hx : T x = (q,1) :=
    complexFibreOriginalLengthTwoEvaluation_coordinate
      C σ hSmooth p W i a hW r z w hz hw
  rintro ⟨b,c⟩
  refine ⟨(b - c*q) • (1 : ComplexFibreOpenSectionRing C σ W) + c • x, ?_⟩
  rw [map_add, map_smul, map_smul, h1, hx]
  apply Prod.ext
  · change (b-c*q)*1 + c*q = b
    ring
  · change (b-c*q)*0 + c*1 = c
    ring

/-- The two original sections (1,x) have determinant exactly ONE
in EVERY length-two quotient, including at the diagonal where
two ordinary evaluations would be linearly dependent. -/
theorem complexFibreOriginalLengthTwoEvaluation_basis_determinant :
    let T := complexFibreOriginalLengthTwoEvaluation
      C σ hSmooth p W i a hW r z w hz
    let x := complexFibreOriginalPrincipalCoordinate C σ hSmooth p W i a hW r
    (T (1 : ComplexFibreOpenSectionRing C σ W)).1 * (T x).2 -
      (T x).1 * (T (1 : ComplexFibreOpenSectionRing C σ W)).2 = 1 := by
  rw [complexFibreOriginalLengthTwoEvaluation_one
    C σ hSmooth p W i a hW r z w hz hw,
    complexFibreOriginalLengthTwoEvaluation_coordinate
    C σ hSmooth p W i a hW r z w hz hw]
  ring

end ArithCoh.Archimedean
