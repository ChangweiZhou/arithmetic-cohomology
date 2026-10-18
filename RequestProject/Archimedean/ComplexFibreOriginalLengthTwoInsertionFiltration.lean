import RequestProject.Archimedean.ComplexFibreOriginalLengthTwoBasis
import RequestProject.Archimedean.ComplexFibreOriginalPointConormalJet

/-!
# Original first/second point-insertion filtration, uniformly across collision

The ORIGINAL point ideal m_z is the kernel of actual affine scheme
evaluation E_z. Restrict the second component of the genuine normalized
two-point evaluation T(z,w) to that ideal.

This gives an ACTUAL linear map
   m_z → ℂ,
whose kernel is exactly m_z m_w and which is SURJECTIVE for every
z,w in the original chart target, INCLUDING w=z.

Off the diagonal it is evaluation at w divided by the actual coordinate
distance (w-z). On the diagonal it is the genuine original Kähler
derivative on m_z, identifying the conormal quotient m_z/m_z².

These are the actual two local successive insertion exact sequences,
not abstract numeric dimensions. The global sheaf-complex filtration
and its comparison to arithmeticInsertion are still separate.
No Lean compilation was performed.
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

local instance originalLengthTwoFiltrationAlgebra :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

/-- The genuine normalized second-insertion quotient map, restricted
to the ACTUAL original Cartier point ideal m_z. Its values are the
actual divided differences, not a chosen jet coordinate. -/
noncomputable def complexFibreOriginalLengthTwoSecondInsertion :
    complexFibreOriginalPointIdealSubmodule
      C σ hSmooth p W i a hW r z →ₗ[ℂ] ℂ :=
  (LinearMap.snd ℂ ℂ ℂ).comp
    ((complexFibreOriginalLengthTwoEvaluation
      C σ hSmooth p W i a hW r z w hz).comp
        (complexFibreOriginalPointIdealSubmodule
          C σ hSmooth p W i a hW r z).subtype)

include hw in
/-- Every desired quotient-coordinate value is attained by an actual
section vanishing at the FIRST point. Construct the section by the
previous actual (1,x) geometric length-two frame with value 0. -/
theorem complexFibreOriginalLengthTwoSecondInsertion_surjective :
    Function.Surjective
      (complexFibreOriginalLengthTwoSecondInsertion
        C σ hSmooth p W i a hW r z w hz) := by
  intro b
  obtain ⟨s, hs⟩ :=
    complexFibreOriginalLengthTwoEvaluation_surjective_coordinate
      C σ hSmooth p W i a hW r z w hz hw (0,b)
  have hsz :
      complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z s = 0 := by
    have h := congrArg Prod.fst hs
    simpa only [complexFibreOriginalLengthTwoEvaluation_apply] using h
  let J := complexFibreOriginalPointIdealSubmodule
    C σ hSmooth p W i a hW r z
  have hsJ : s ∈ J := hsz
  refine ⟨⟨s, hsJ⟩, ?_⟩
  exact congrArg Prod.snd hs

include hw in
/-- Kernel of the ACTUAL second insertion is precisely the product
of the actual two original point ideals. This includes the square
ideal when both points coincide. -/
theorem complexFibreOriginalLengthTwoSecondInsertion_kernel_iff_product
    (t : ComplexFibreOpenSectionRing C σ W)
    (hker : RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z).toRingHom =
        Ideal.span {t})
    (s : complexFibreOriginalPointIdealSubmodule
      C σ hSmooth p W i a hW r z) :
    s ∈ (complexFibreOriginalLengthTwoSecondInsertion
      C σ hSmooth p W i a hW r z w hz).ker ↔
    (s : ComplexFibreOpenSectionRing C σ W) ∈
      (RingHom.ker
        (complexFibrePrincipalChartEvaluationAlgHom
          C σ hSmooth p W i a hW r z).toRingHom) *
      (RingHom.ker
        (complexFibrePrincipalChartEvaluationAlgHom
          C σ hSmooth p W i a hW r w).toRingHom) := by
  let T := complexFibreOriginalLengthTwoEvaluation
    C σ hSmooth p W i a hW r z w hz
  have hz0 :
      complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z
        (s : ComplexFibreOpenSectionRing C σ W) = 0 := s.property
  have hT : (T (s : ComplexFibreOpenSectionRing C σ W)).1 = 0 := by
    simpa only [T, complexFibreOriginalLengthTwoEvaluation_apply] using hz0
  have hp := complexFibreOriginalLengthTwoEvaluation_zero_iff_product
    C σ hSmooth p W i a hW r z w hz hw t
      (s : ComplexFibreOpenSectionRing C σ W) hker
  change (T (s : ComplexFibreOpenSectionRing C σ W)).2 = 0 ↔ _
  constructor
  · intro hs
    apply hp.mp
    exact Prod.ext hT hs
  · intro hs
    exact congrArg Prod.snd (hp.mpr hs)

/-- Away from collision the original second insertion is exactly the
SECOND original point evaluation scaled by reciprocal separation.
The first point value vanishes by membership in the original ideal. -/
theorem complexFibreOriginalLengthTwoSecondInsertion_offdiag
    (hzw : w ≠ z)
    (s : complexFibreOriginalPointIdealSubmodule
      C σ hSmooth p W i a hW r z) :
    complexFibreOriginalLengthTwoSecondInsertion
      C σ hSmooth p W i a hW r z w hz s =
      complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r w
        (s : ComplexFibreOpenSectionRing C σ W) / (w-z) := by
  have hz0 :
      complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z
        (s : ComplexFibreOpenSectionRing C σ W) = 0 := s.property
  simp only [complexFibreOriginalLengthTwoSecondInsertion, LinearMap.comp_apply,
    Submodule.subtype_apply, LinearMap.snd_apply,
    complexFibreOriginalLengthTwoEvaluation_apply]
  rw [dslope_of_ne _ hzw, slope_def_field, hz0, sub_zero]

/-- At collision this same exact second insertion map IS the already
constructed original conormal Kähler derivative m_z → ℂ.
No independent repeated-point map is chosen. -/
theorem complexFibreOriginalLengthTwoSecondInsertion_diagonal
    (s : complexFibreOriginalPointIdealSubmodule
      C σ hSmooth p W i a hW r z) :
    complexFibreOriginalLengthTwoSecondInsertion
      C σ hSmooth p W i a hW r z z hz s =
    complexFibreOriginalPointConormalDerivative
      C σ hSmooth p W i a hW r z hz s := by
  simp only [complexFibreOriginalLengthTwoSecondInsertion, LinearMap.comp_apply,
    Submodule.subtype_apply, LinearMap.snd_apply,
    complexFibreOriginalLengthTwoEvaluation_apply]
  change _ =
    deriv (fun x => complexFibrePrincipalChartEvaluationAlgHom
      C σ hSmooth p W i a hW r x
        (s : ComplexFibreOpenSectionRing C σ W)) z
  rw [dslope_same]

end ArithCoh.Archimedean
