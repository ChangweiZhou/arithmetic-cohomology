import RequestProject.Archimedean.ComplexFibreOriginalLengthTwoBasis
import RequestProject.Archimedean.ComplexFibreOriginalFirstJetDeterminant

/-!
# The *algebra* of the original length-two point quotient

The previous sources constructed the original smooth curve's actual affine
section ring, its normalized length-two evaluation T(z,w), and a geometric
frame (1,x). Here we prove that T respects multiplication, not merely
the underlying two-dimensional complex vector space.

Write h=w-z. In the original normalized coordinates, the product is

    (a,b) ⋆_h (c,d) = (ac, ad+bc+hbd).

At collision h=0 this is the dual-number algebra. Off the diagonal
it is the transported multiplication of the two ORIGINAL evaluations.
The hbd term is essential: discarding it would incorrectly treat
distinct geometric points as an infinitesimal doubled point.

We derive the product law from original sheaf-section evaluations and
the already constructed Kähler derivative. No artificial ring
homomorphism from the curve is assumed.

This is source only; no Lean compilation has been performed.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean

/-- Multiplication on the two original normalized quotient coordinates.
The parameter is the ACTUAL chart-coordinate separation w-z. -/
def originalLengthTwoPairMul (h : ℂ) (v u : ℂ × ℂ) : ℂ × ℂ :=
  (v.1 * u.1, v.1 * u.2 + u.1 * v.2 + h * v.2 * u.2)

/-- The unit vector is the original constant section (1,0), NOT
the ordinary componentwise-ring unit (1,1). -/
def originalLengthTwoPairOne : ℂ × ℂ := (1,0)

/-- The infinitesimal generator, which becomes a genuine idempotent
multiple away from collision, in the ORIGINAL normalized frame. -/
def originalLengthTwoPairParameter : ℂ × ℂ := (0,1)

theorem originalLengthTwoPairMul_comm (h : ℂ) (u v : ℂ × ℂ) :
    originalLengthTwoPairMul h u v =
      originalLengthTwoPairMul h v u := by
  apply Prod.ext <;> simp only [originalLengthTwoPairMul] <;> ring

theorem originalLengthTwoPairMul_assoc (h : ℂ) (u v w : ℂ × ℂ) :
    originalLengthTwoPairMul h (originalLengthTwoPairMul h u v) w =
      originalLengthTwoPairMul h u (originalLengthTwoPairMul h v w) := by
  apply Prod.ext <;> simp only [originalLengthTwoPairMul] <;> ring

theorem originalLengthTwoPairMul_one_left (h : ℂ) (v : ℂ × ℂ) :
    originalLengthTwoPairMul h originalLengthTwoPairOne v = v := by
  cases v with
  | mk a b =>
      apply Prod.ext <;>
        simp only [originalLengthTwoPairMul, originalLengthTwoPairOne,
          Prod.fst, Prod.snd, one_mul, zero_mul, add_zero, zero_add]

theorem originalLengthTwoPairMul_one_right (h : ℂ) (v : ℂ × ℂ) :
    originalLengthTwoPairMul h v originalLengthTwoPairOne = v := by
  rw [originalLengthTwoPairMul_comm]
  exact originalLengthTwoPairMul_one_left h v

theorem originalLengthTwoPairMul_add_right
    (h : ℂ) (u v w : ℂ × ℂ) :
    originalLengthTwoPairMul h u (v+w) =
      originalLengthTwoPairMul h u v +
        originalLengthTwoPairMul h u w := by
  apply Prod.ext <;> simp only [originalLengthTwoPairMul,
    Prod.fst_add, Prod.snd_add, Prod.fst, Prod.snd] <;> ring

theorem originalLengthTwoPairMul_add_left
    (h : ℂ) (u v w : ℂ × ℂ) :
    originalLengthTwoPairMul h (u+v) w =
      originalLengthTwoPairMul h u w +
        originalLengthTwoPairMul h v w := by
  rw [originalLengthTwoPairMul_comm,
    originalLengthTwoPairMul_add_right]
  rw [originalLengthTwoPairMul_comm h w u,
      originalLengthTwoPairMul_comm h w v]

/-- The actual parameter obeys ε² = hε, including the dual-number
relation ε²=0 at h=0. -/
theorem originalLengthTwoPairParameter_square (h : ℂ) :
    originalLengthTwoPairMul h originalLengthTwoPairParameter
      originalLengthTwoPairParameter =
      h • originalLengthTwoPairParameter := by
  apply Prod.ext <;>
    simp only [originalLengthTwoPairMul, originalLengthTwoPairParameter,
      Prod.fst, Prod.snd, smul_eq_mul, Prod.smul_mk] <;> ring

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

local instance originalLengthTwoMultiplicationAlgebra :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

/-- Analytic divided differences of two actual original sections
obey exactly the twisted product law, including on the diagonal.
The hbd term is forced by the second original point evaluation. -/
theorem complexFibreOriginalLengthTwo_dslope_mul
    (s t : ComplexFibreOpenSectionRing C σ W) :
    let E := complexFibrePrincipalChartEvaluationAlgHom
      C σ hSmooth p W i a hW r
    dslope (fun x => E x (s*t)) z w =
      E z s * dslope (fun x => E x t) z w +
      E z t * dslope (fun x => E x s) z w +
        (w-z) * dslope (fun x => E x s) z w *
          dslope (fun x => E x t) z w := by
  let E := complexFibrePrincipalChartEvaluationAlgHom
    C σ hSmooth p W i a hW r
  by_cases h : w = z
  · subst w
    simp only [dslope_same, sub_self, zero_mul, add_zero]
    have hh := complexFibrePrincipalOriginalDerivative_mul
      C σ hSmooth p W i a hW r z hz s t
    exact hh
  · have hs : E w s =
        E z s + (w-z) * dslope (fun x => E x s) z w := by
      have hh := sub_smul_dslope (fun x => E x s) z w
      calc
        E w s = (E w s - E z s) + E z s := by ring
        _ = E z s + (w-z) * dslope (fun x => E x s) z w := by
          rw [← show (w-z) * dslope (fun x => E x s) z w =
            E w s - E z s from by simpa only [smul_eq_mul] using hh]
          ring
    have ht : E w t =
        E z t + (w-z) * dslope (fun x => E x t) z w := by
      have hh := sub_smul_dslope (fun x => E x t) z w
      calc
        E w t = (E w t - E z t) + E z t := by ring
        _ = E z t + (w-z) * dslope (fun x => E x t) z w := by
          rw [← show (w-z) * dslope (fun x => E x t) z w =
            E w t - E z t from by simpa only [smul_eq_mul] using hh]
          ring
    rw [dslope_of_ne _ h, slope_def_field]
    change
      (E w (s*t) - E z (s*t)) / (w-z) =
        E z s * dslope (fun x => E x t) z w +
        E z t * dslope (fun x => E x s) z w +
          (w-z) * dslope (fun x => E x s) z w *
            dslope (fun x => E x t) z w
    rw [map_mul, map_mul, hs, ht]
    field_simp [sub_ne_zero.mpr h]
    ring

/-- The normalized length-two quotient evaluation is multiplicative
in the genuine original section ring. The target multiplication is
derived, rather than assumed to be the ordinary product-ring structure. -/
theorem complexFibreOriginalLengthTwoEvaluation_mul
    (s t : ComplexFibreOpenSectionRing C σ W) :
    complexFibreOriginalLengthTwoEvaluation
      C σ hSmooth p W i a hW r z w hz (s*t) =
    originalLengthTwoPairMul (w-z)
      (complexFibreOriginalLengthTwoEvaluation
        C σ hSmooth p W i a hW r z w hz s)
      (complexFibreOriginalLengthTwoEvaluation
        C σ hSmooth p W i a hW r z w hz t) := by
  simp only [complexFibreOriginalLengthTwoEvaluation_apply,
    originalLengthTwoPairMul]
  apply Prod.ext
  · exact map_mul _ _ _
  · exact complexFibreOriginalLengthTwo_dslope_mul
      C σ hSmooth p W i a hW r z w hz hw s t

/-- The original constant section gives the TRUE unit of the
length-two quotient, including at a collision. -/
theorem complexFibreOriginalLengthTwoEvaluation_unit :
    complexFibreOriginalLengthTwoEvaluation
      C σ hSmooth p W i a hW r z w hz
        (1 : ComplexFibreOpenSectionRing C σ W) =
      originalLengthTwoPairOne :=
  complexFibreOriginalLengthTwoEvaluation_one
    C σ hSmooth p W i a hW r z w hz hw

end ArithCoh.Archimedean
