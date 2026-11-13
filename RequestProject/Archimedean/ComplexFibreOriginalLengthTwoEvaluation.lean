import RequestProject.Archimedean.ComplexFibreOriginalTwoPointJetDegeneration
import RequestProject.Archimedean.ComplexFibreOriginalFirstJetExactKernel

/-!
# A single genuine geometric length-two evaluation across the diagonal

On the ORIGINAL complex fibre's affine section ring, define a normalized
length-two evaluation operator:
  T(z,w)(s) = (s(z), (s(w)-s(z))/(w-z)) if w != z;
  T(z,z)(s) = (s(z), s'(z)).

The derivative is the ALREADY CONSTRUCTED original Kähler point derivation.
The map is defined as an actual ℂ-linear map on original sheaf sections,
not as a function on a free synthetic two-dimensional model.

All sections vary analytically through collision, because their second
components are the genuine analytic divided differences. The map is onto
ℂ² both on and off the diagonal. Its kernel, at EVERY pair, is precisely
the product of the two ACTUAL point evaluation ideals:
  ker T(z,w) = m_z m_w
(including m_z² at z=w). This is the local finite-flat length-two
quotient on the original curve required for the TWO insertion maps.

The original sheaf-level exact sequences, quotient determinant's global
line, metric normalization and arithmetic insertion comparison remain open.
This file is uncompiled by request.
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

local instance originalLengthTwoEvaluationAlgebra :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

/-- A genuine original length-two point-evaluation family. At a
collision the derivative is that of the ORIGINAL point Kähler
differential, not two identical value evaluations. -/
noncomputable def complexFibreOriginalLengthTwoEvaluation
    (z w : ℂ)
    (hz : z ∈ (complexFibrePrincipalChart
      C σ hSmooth p W i a hW r).target) :
    ComplexFibreOpenSectionRing C σ W →ₗ[ℂ] ℂ × ℂ := by
  classical
  by_cases h : w = z
  · exact complexFibrePrincipalOriginalFirstJet
      C σ hSmooth p W i a hW r z hz
  · exact LinearMap.prod
      (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z).toLinearMap
      ((w-z)⁻¹ •
        ((complexFibrePrincipalChartEvaluationAlgHom
            C σ hSmooth p W i a hW r w).toLinearMap -
         (complexFibrePrincipalChartEvaluationAlgHom
            C σ hSmooth p W i a hW r z).toLinearMap))

/-- The new operator is LITERALLY the original analytic
value-and-divided-difference map for every section, including
the derivative value at collision. -/
theorem complexFibreOriginalLengthTwoEvaluation_apply
    (z w : ℂ)
    (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
    (s : ComplexFibreOpenSectionRing C σ W) :
    complexFibreOriginalLengthTwoEvaluation
        C σ hSmooth p W i a hW r z w hz s =
      (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z s,
       dslope (fun x => complexFibrePrincipalChartEvaluationAlgHom
         C σ hSmooth p W i a hW r x s) z w) := by
  classical
  by_cases h : w = z
  · subst w
    simp only [complexFibreOriginalLengthTwoEvaluation, ↓reduceDIte,
      complexFibrePrincipalOriginalFirstJet_apply, dslope_same]
  · simp only [complexFibreOriginalLengthTwoEvaluation, dif_neg h]
    change
      (complexFibrePrincipalChartEvaluationAlgHom
         C σ hSmooth p W i a hW r z s,
       (w-z)⁻¹ *
         (complexFibrePrincipalChartEvaluationAlgHom
            C σ hSmooth p W i a hW r w s -
          complexFibrePrincipalChartEvaluationAlgHom
            C σ hSmooth p W i a hW r z s)) = _
    apply Prod.ext
    · rfl
    · rw [dslope_of_ne _ h, slope_def_field, div_eq_mul_inv]
      ring

/-- The family is SURJECTIVE also at collision. Off the diagonal
the original geometric coordinate interpolates two arbitrary point
values; the invertible divided-difference change of coordinates
preserves surjectivity. At collision use the true simple Cartier
generator and first-jet surjectivity. -/
theorem complexFibreOriginalLengthTwoEvaluation_surjective
    (z w : ℂ)
    (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
    (hw : w ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
    (t : ComplexFibreOpenSectionRing C σ W)
    (hker : RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z).toRingHom =
        Ideal.span {t}) :
    Function.Surjective
      (complexFibreOriginalLengthTwoEvaluation
        C σ hSmooth p W i a hW r z w hz) := by
  classical
  by_cases h : w = z
  · subst w
    simpa only [complexFibreOriginalLengthTwoEvaluation,
      dif_pos rfl] using
      (complexFibrePrincipalOriginalFirstJet_surjective_of_cartier
        C σ hSmooth p W i a hW r z hz t hker)
  · intro bc
    obtain ⟨s, hs⟩ :=
      complexFibrePrincipalOriginalTwoPointEvaluation_surjective
        C σ hSmooth p W i a hW r z w hz hw (Ne.symm h)
        (bc.1, bc.1 + (w-z)*bc.2)
    have hs0 :
        complexFibrePrincipalChartEvaluationAlgHom
          C σ hSmooth p W i a hW r z s = bc.1 := by
      have hh := congrArg Prod.fst hs
      simpa only [complexFibrePrincipalOriginalTwoPointEvaluation_apply] using hh
    have hs1 :
        complexFibrePrincipalChartEvaluationAlgHom
          C σ hSmooth p W i a hW r w s = bc.1 + (w-z)*bc.2 := by
      have hh := congrArg Prod.snd hs
      simpa only [complexFibrePrincipalOriginalTwoPointEvaluation_apply] using hh
    refine ⟨s, ?_⟩
    rw [complexFibreOriginalLengthTwoEvaluation_apply]
    have hdslope :
        dslope (fun x => complexFibrePrincipalChartEvaluationAlgHom
          C σ hSmooth p W i a hW r x s) z w =
        (complexFibrePrincipalChartEvaluationAlgHom
          C σ hSmooth p W i a hW r w s -
         complexFibrePrincipalChartEvaluationAlgHom
          C σ hSmooth p W i a hW r z s) / (w-z) := by
      rw [dslope_of_ne _ h, slope_def_field]
    rw [hdslope, hs0, hs1]
    apply Prod.ext
    · rfl
    · change (bc.1 + (w-z)*bc.2 - bc.1)/(w-z) = bc.2
      have hn : w-z ≠ 0 := sub_ne_zero.mpr h
      field_simp [hn]
      ring

/-- Original length-two kernel is the actual PRODUCT of both
original Cartier point ideals. In particular the collision fibre
has square ideal, not a doubled evaluation with rank one. -/
theorem complexFibreOriginalLengthTwoEvaluation_zero_iff_product
    (z w : ℂ)
    (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
    (hw : w ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
    (t s : ComplexFibreOpenSectionRing C σ W)
    (hker : RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z).toRingHom =
        Ideal.span {t}) :
    complexFibreOriginalLengthTwoEvaluation
      C σ hSmooth p W i a hW r z w hz s = (0,0) ↔
    s ∈
      (RingHom.ker (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z).toRingHom) *
      (RingHom.ker (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r w).toRingHom) := by
  classical
  by_cases h : w = z
  · subst w
    simpa only [complexFibreOriginalLengthTwoEvaluation,
      dif_pos rfl, pow_two] using
      (complexFibrePrincipalOriginalFirstJet_kernel_iff_pointIdealSq
        C σ hSmooth p W i a hW r z hz t s hker)
  · let E := complexFibrePrincipalChartEvaluationAlgHom
      C σ hSmooth p W i a hW r
    have hd :
        complexFibreOriginalLengthTwoEvaluation
          C σ hSmooth p W i a hW r z w hz s = (0,0) ↔
        complexFibrePrincipalOriginalTwoPointEvaluation
          C σ hSmooth p W i a hW r z w s = (0,0) := by
      rw [complexFibreOriginalLengthTwoEvaluation_apply,
        complexFibrePrincipalOriginalTwoPointEvaluation_apply]
      constructor
      · intro hh
        have hz0 : E z s = 0 := congrArg Prod.fst hh
        have hdz : dslope (fun x => E x s) z w = 0 :=
          congrArg Prod.snd hh
        have heq :
            (w-z) * dslope (fun x => E x s) z w = E w s - E z s := by
          simpa only [smul_eq_mul] using
            (sub_smul_dslope (fun x => E x s) z w)
        rw [hdz, mul_zero, hz0, sub_zero] at heq
        exact Prod.ext hz0 heq.symm
      · intro hh
        have hz0 : E z s = 0 := congrArg Prod.fst hh
        have hw0 : E w s = 0 := congrArg Prod.snd hh
        apply Prod.ext
        · exact hz0
        · rw [dslope_of_ne _ h, slope_def_field, hz0, hw0]
          simp
    exact hd.trans
      (complexFibrePrincipalOriginalTwoPointEvaluation_zero_iff_product
        C σ hSmooth p W i a hW r z w hz hw (Ne.symm h) s)

/-- The normalized operator has the ACTUAL two-dimensional quotient
at EVERY pair, including collision. This is a genuine flatness-sized
local statement, not yet a proof of the global relative divisor. -/
noncomputable def complexFibreOriginalLengthTwoQuotientEquiv
    (z w : ℂ)
    (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
    (hw : w ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
    (t : ComplexFibreOpenSectionRing C σ W)
    (hker : RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z).toRingHom =
        Ideal.span {t}) :
    (ComplexFibreOpenSectionRing C σ W ⧸
      (complexFibreOriginalLengthTwoEvaluation
        C σ hSmooth p W i a hW r z w hz).ker) ≃ₗ[ℂ] ℂ × ℂ :=
  (complexFibreOriginalLengthTwoEvaluation
    C σ hSmooth p W i a hW r z w hz).quotKerEquivOfSurjective
      (complexFibreOriginalLengthTwoEvaluation_surjective
        C σ hSmooth p W i a hW r z w hz hw t hker)

end ArithCoh.Archimedean
