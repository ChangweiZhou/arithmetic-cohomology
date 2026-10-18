import RequestProject.Archimedean.ComplexFibreOriginalLengthTwoExactFiltrationSquare
import RequestProject.Archimedean.ComplexFibreOriginalTwoPointJetDegeneration
import Mathlib.LinearAlgebra.Prod

/-!
# Adjacent-swap coherence of the ORIGINAL normalized length-two quotient

The source has constructed actual first/second insertion exact rows
and filtration squares inside Γ(W,O), including the repeated-point
case. Here we derive the real change of quotient coordinates when
the two ORIGINAL geometric points are swapped.

Let T(z,w)(s) = (s(z), dslope(s,z,w)). Then the reverse order satisfies
  T(w,z)(s) = (s(z) + (w-z)*dslope(s,z,w), dslope(s,z,w)).
This is the UNIPOTENT upper-shear matrix
  [[1, w-z], [0,1]]
with exact determinant 1, including at w=z.

Therefore the original NORMALIZED length-two determinant coordinates
agree under adjacent swap. The raw evaluation determinant is
antisymmetric, but the geometric separation factor is also
antisymmetric, so they cancel. No arbitrary chosen sign or
comparison isometry is assumed.

This is genuine source-level degree-zero insertion/order coherence,
NOT the still-open graded two-term arithmeticInsertion isometry,
theta descent or arithmetic RR. No compilation was run.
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
  (z w : ℂ)
  (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
  (hw : w ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)

local instance originalLengthTwoSwapAlgebra :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

/-- The divided difference is symmetric in its two arguments, even
when the points coincide. This uses the actual Mathlib dslope identity;
no differentiability hypothesis or diagonal limiting convention is
added to the given definition of dslope. -/
private theorem original_dslope_swap (f : ℂ → ℂ) (z w : ℂ) :
    dslope f w z = dslope f z w := by
  by_cases h : w = z
  · subst w
    rfl
  · have ha : (w-z) * dslope f z w = f w - f z := by
      simpa only [smul_eq_mul] using (sub_smul_dslope f z w)
    have hb : (z-w) * dslope f w z = f z - f w := by
      simpa only [smul_eq_mul] using (sub_smul_dslope f w z)
    have hb' : (w-z) * dslope f w z = f w - f z := by
      calc
        _ = -((z-w) * dslope f w z) := by ring
        _ = -(f z - f w) := by rw [hb]
        _ = f w - f z := by ring
    exact mul_left_cancel₀ (sub_ne_zero.mpr h) (hb'.trans ha.symm)

/-- The ACTUAL order reversal on normalized quotient coordinates.
It is an upper shear of determinant ONE, not a signed transposition
of the unnormalized pair of point evaluations. -/
def complexFibreOriginalLengthTwoSwapShear : ℂ × ℂ →ₗ[ℂ] ℂ :=
  (LinearMap.fst ℂ ℂ ℂ) +
    (w-z) • (LinearMap.snd ℂ ℂ ℂ)

/-- Both coordinates of the original order change, in the original
two-dimensional quotient's coefficient carrier. -/
def complexFibreOriginalLengthTwoSwap : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ :=
  LinearMap.prod
    (complexFibreOriginalLengthTwoSwapShear z w)
    (LinearMap.snd ℂ ℂ ℂ)

@[simp]
theorem complexFibreOriginalLengthTwoSwap_apply (v : ℂ × ℂ) :
    complexFibreOriginalLengthTwoSwap z w v =
      (v.1 + (w-z)*v.2, v.2) := by
  rfl

/-- ACTUAL map-level coherence of the two original point evaluation
orders, including collision. The needed first-component relation is
the original section's divided-difference formula. -/
theorem complexFibreOriginalLengthTwoEvaluation_swap
    (s : ComplexFibreOpenSectionRing C σ W) :
    complexFibreOriginalLengthTwoEvaluation
      C σ hSmooth p W i a hW r w z hw s =
    complexFibreOriginalLengthTwoSwap z w
      (complexFibreOriginalLengthTwoEvaluation
        C σ hSmooth p W i a hW r z w hz s) := by
  rw [complexFibreOriginalLengthTwoEvaluation_apply,
    complexFibreOriginalLengthTwoEvaluation_apply,
    complexFibreOriginalLengthTwoSwap_apply]
  let E := complexFibrePrincipalChartEvaluationAlgHom
    C σ hSmooth p W i a hW r
  apply Prod.ext
  · change E w s =
      E z s + (w-z) * dslope (fun x => E x s) z w
    have h := sub_smul_dslope (fun x => E x s) z w
    have hh : (w-z) * dslope (fun x => E x s) z w =
        E w s - E z s := by
      simpa only [smul_eq_mul] using h
    calc
      E w s = E w s - E z s + E z s := by ring
      _ = (w-z) * dslope (fun x => E x s) z w + E z s := by rw [← hh]
      _ = E z s + (w-z) * dslope (fun x => E x s) z w := by ring
  · exact original_dslope_swap (fun x => E x s) z w

/-- The original order-reversal coefficient map has determinant ONE,
so it preserves the wedge coefficient of ANY two quotient vectors. -/
theorem complexFibreOriginalLengthTwoSwap_preserves_det
    (v u : ℂ × ℂ) :
    (complexFibreOriginalLengthTwoSwap z w v).1 *
        (complexFibreOriginalLengthTwoSwap z w u).2 -
      (complexFibreOriginalLengthTwoSwap z w u).1 *
        (complexFibreOriginalLengthTwoSwap z w v).2 =
    v.1 * u.2 - u.1 * v.2 := by
  rw [complexFibreOriginalLengthTwoSwap_apply,
    complexFibreOriginalLengthTwoSwap_apply]
  ring

include hz hw in
/-- The original normalized two-point determinant is symmetric in
the two ACTUAL points, even at collision. This is the local
geometric adjacent-swap coherence with the correct normalization. -/
theorem complexFibreOriginalTwoPointNormalizedDet_swap
    (s t : ComplexFibreOpenSectionRing C σ W) :
    complexFibreOriginalTwoPointNormalizedDet
      C σ hSmooth p W i a hW r z w s t =
    complexFibreOriginalTwoPointNormalizedDet
      C σ hSmooth p W i a hW r w z s t := by
  let L := complexFibreOriginalLengthTwoEvaluation
    C σ hSmooth p W i a hW r z w hz
  let R := complexFibreOriginalLengthTwoEvaluation
    C σ hSmooth p W i a hW r w z hw
  have hs : R s = complexFibreOriginalLengthTwoSwap z w (L s) :=
    complexFibreOriginalLengthTwoEvaluation_swap
      C σ hSmooth p W i a hW r z w hz hw s
  have ht : R t = complexFibreOriginalLengthTwoSwap z w (L t) :=
    complexFibreOriginalLengthTwoEvaluation_swap
      C σ hSmooth p W i a hW r z w hz hw t
  have hdet := complexFibreOriginalLengthTwoSwap_preserves_det
    z w (L s) (L t)
  rw [← hs, ← ht] at hdet
  have hl :
      complexFibreOriginalTwoPointNormalizedDet
        C σ hSmooth p W i a hW r z w s t =
        (L s).1 * (L t).2 - (L t).1 * (L s).2 := by
    rw [complexFibreOriginalLengthTwoEvaluation_apply,
      complexFibreOriginalLengthTwoEvaluation_apply]
    rfl
  have hr :
      complexFibreOriginalTwoPointNormalizedDet
        C σ hSmooth p W i a hW r w z s t =
        (R s).1 * (R t).2 - (R t).1 * (R s).2 := by
    rw [complexFibreOriginalLengthTwoEvaluation_apply,
      complexFibreOriginalLengthTwoEvaluation_apply]
    rfl
  exact hl.trans (hdet.symm.trans hr.symm)

end ArithCoh.Archimedean
