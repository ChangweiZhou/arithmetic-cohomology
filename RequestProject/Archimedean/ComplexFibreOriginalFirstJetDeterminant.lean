import RequestProject.Archimedean.ComplexFibreOriginalFirstJetSurjection
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Multiplication and determinants of genuine original geometric point jets

This works on the ORIGINAL complex-fibre affine structure-sheaf section
ring, with its actual principal point evaluator and Kähler derivative.
The order-two jet is the previously constructed map (value, derivative).

The Leibniz rule produces the upper-triangular multiplication matrix
  J_p(u s) = (u(p)s(p), u(p)s'(p)+u'(p)s(p)).
Consequently simultaneous multiplication of two ORIGINAL sections by
the same u changes their 2-by-2 jet determinant by u(p)^2, with the
off-diagonal derivative terms cancelling exactly.

This is the actual determinant-coordinate computation for the
coincident-point quotient, not a free scalar determinant model. A
later geometric insertion comparison must still transport it into
the actual determinant-of-cohomology line.

No Lean compilation was requested or performed.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves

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

local instance actualFirstJetMultiplicationAlgebra :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

/-- The original Kähler derivative satisfies the true point-evaluation
Leibniz rule; both factors are actual structure-sheaf sections. -/
theorem complexFibrePrincipalOriginalDerivative_mul
    (s t : ComplexFibreOpenSectionRing C σ W) :
    complexFibrePrincipalChartDerivativeLinear
      C σ hSmooth p W i a hW r z hz (s * t) =
      complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z s *
          complexFibrePrincipalChartDerivativeLinear
            C σ hSmooth p W i a hW r z hz t +
      complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z t *
          complexFibrePrincipalChartDerivativeLinear
            C σ hSmooth p W i a hW r z hz s := by
  let E := complexFibrePrincipalChartEvaluationAlgHom
    C σ hSmooth p W i a hW r
  change deriv (fun w => E w (s * t)) z =
    E z s * deriv (fun w => E w t) z +
    E z t * deriv (fun w => E w s) z
  have hf :
      (fun w => E w (s * t)) =
        (fun w => E w s * E w t) := by
    funext w
    exact map_mul (E w) s t
  rw [hf, deriv_fun_mul
    ((complexFibrePrincipalChartEvaluationAlgHom_analytic
      C σ hSmooth p W i a hW r s z hz).differentiableAt)
    ((complexFibrePrincipalChartEvaluationAlgHom_analytic
      C σ hSmooth p W i a hW r t z hz).differentiableAt)]
  ring

/-- First jets multiply by the actual original upper-triangular
matrix determined by the point value and Kähler derivative of u. -/
theorem complexFibrePrincipalOriginalFirstJet_mul
    (u s : ComplexFibreOpenSectionRing C σ W) :
    complexFibrePrincipalOriginalFirstJet
      C σ hSmooth p W i a hW r z hz (u * s) =
    let J := complexFibrePrincipalOriginalFirstJet
      C σ hSmooth p W i a hW r z hz
    ((J u).1 * (J s).1,
     (J u).1 * (J s).2 + (J s).1 * (J u).2) := by
  apply Prod.ext
  · change
      complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z (u * s) =
      complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z u *
      complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z s
    exact map_mul _ _ _
  · exact complexFibrePrincipalOriginalDerivative_mul
      C σ hSmooth p W i a hW r z hz u s

/-- The determinant of two genuinely evaluated original first jets;
it is the wedge coefficient of the actual doubled-point quotient. -/
def complexFibrePrincipalOriginalFirstJetDet
    (s t : ComplexFibreOpenSectionRing C σ W) : ℂ :=
  let J := complexFibrePrincipalOriginalFirstJet
    C σ hSmooth p W i a hW r z hz
  (J s).1 * (J t).2 - (J t).1 * (J s).2

/-- Swapping two actual sections reverses their oriented jet determinant. -/
theorem complexFibrePrincipalOriginalFirstJetDet_swap
    (s t : ComplexFibreOpenSectionRing C σ W) :
    complexFibrePrincipalOriginalFirstJetDet
      C σ hSmooth p W i a hW r z hz t s =
    -complexFibrePrincipalOriginalFirstJetDet
      C σ hSmooth p W i a hW r z hz s t := by
  unfold complexFibrePrincipalOriginalFirstJetDet
  ring

/-- The original doubled-point determinant has the exact weight TWO
under multiplication of both original sections by u. This is the
required coincident-point diagonal factor (no derivative-of-u defect). -/
theorem complexFibrePrincipalOriginalFirstJetDet_mul
    (u s t : ComplexFibreOpenSectionRing C σ W) :
    complexFibrePrincipalOriginalFirstJetDet
      C σ hSmooth p W i a hW r z hz (u * s) (u * t) =
      (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z u) ^ 2 *
      complexFibrePrincipalOriginalFirstJetDet
        C σ hSmooth p W i a hW r z hz s t := by
  let E := complexFibrePrincipalChartEvaluationAlgHom
    C σ hSmooth p W i a hW r z
  let D := complexFibrePrincipalChartDerivativeLinear
    C σ hSmooth p W i a hW r z hz
  have hs := complexFibrePrincipalOriginalDerivative_mul
    C σ hSmooth p W i a hW r z hz u s
  have ht := complexFibrePrincipalOriginalDerivative_mul
    C σ hSmooth p W i a hW r z hz u t
  change E (u * s) * D (u * t) - E (u * t) * D (u * s) =
    (E u) ^ 2 * (E s * D t - E t * D s)
  rw [show E (u * s) = E u * E s from map_mul E u s,
    show E (u * t) = E u * E t from map_mul E u t, hs, ht]
  ring

/-- The original simple Cartier generator gives a NONZERO oriented
basis (constant section, Cartier equation) of the actual two-jet quotient.
The determinant equals the TRUE first derivative of the original equation. -/
theorem complexFibrePrincipalOriginalFirstJetDet_cartier_basis
    (t : ComplexFibreOpenSectionRing C σ W)
    (hker : RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z).toRingHom =
        Ideal.span {t}) :
    complexFibrePrincipalOriginalFirstJetDet
      C σ hSmooth p W i a hW r z hz
      (1 : ComplexFibreOpenSectionRing C σ W) t =
        complexFibrePrincipalChartDerivativeLinear
          C σ hSmooth p W i a hW r z hz t ∧
      complexFibrePrincipalOriginalFirstJetDet
        C σ hSmooth p W i a hW r z hz
        (1 : ComplexFibreOpenSectionRing C σ W) t ≠ 0 := by
  have ht := complexFibrePrincipalOriginalFirstJet_generator
    C σ hSmooth p W i a hW r z hz t hker
  have h1 := complexFibrePrincipalOriginalFirstJet_constant
    C σ hSmooth p W i a hW r z hz (1 : ℂ)
  have hJone :
      complexFibrePrincipalOriginalFirstJet
        C σ hSmooth p W i a hW r z hz
        (1 : ComplexFibreOpenSectionRing C σ W) = (1, 0) := by
    simpa only [map_one] using h1
  have hd :
      complexFibrePrincipalOriginalFirstJetDet
        C σ hSmooth p W i a hW r z hz 1 t =
      complexFibrePrincipalChartDerivativeLinear
        C σ hSmooth p W i a hW r z hz t := by
    unfold complexFibrePrincipalOriginalFirstJetDet
    simp only []
    rw [hJone, ht.1]
    simp only [one_mul, mul_zero, sub_zero]
    rfl
  exact ⟨hd, hd.symm ▸ ht.2⟩

end ArithCoh.Archimedean
