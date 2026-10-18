import RequestProject.Archimedean.ComplexFibreOriginalDoublePointAffineScheme
import RequestProject.Archimedean.ComplexFibreOriginalLengthTwoEvaluation

/-!
# Both endpoints of the TRUE original complex-fibre double-point scheme

The actual original affine-curve double-point quotient is a genuine
quadratic algebra Q(z,w)=ℂ[ε]/(ε²-(w-z)ε), obtained by an actual
surjective original structure-sheaf map
  F_{z,w}: Γ(W,O_X) →ₐ[ℂ] Q(z,w).

This file constructs the TWO actual ℂ-algebra evaluations of Q at
ε=0 and ε=w-z, and proves that their composites with F_{z,w}
are precisely the ORIGINAL complex scheme-valued point-evaluation
homomorphisms E_z and E_w.

The two evaluations may coincide when z=w, correctly expressing
the fact that Q(z,z) is a NONREDUCED double point with one
underlying point. They still arise from the SAME original
quadratic scheme rather than from an assumed pair of fibres.

This is a needed map-level geometric support check before gluing
the original length-two family on the genuine curve.
Not compiled by request.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves

namespace ArithCoh.Archimedean

/-- First endpoint of the genuine quadratic double-point algebra. -/
def complexFibreOriginalDoublePoint_evalFirst (z w : ℂ) :
    QuadraticAlgebra ℂ (0 : ℂ) (w-z) →ₐ[ℂ] ℂ :=
  QuadraticAlgebra.lift ⟨(0:ℂ), by simp⟩

/-- Second endpoint of the genuine quadratic double-point algebra.
At collision the value of the quadratic generator is again zero,
but the algebra retains its length-two nilpotent. -/
def complexFibreOriginalDoublePoint_evalSecond (z w : ℂ) :
    QuadraticAlgebra ℂ (0 : ℂ) (w-z) →ₐ[ℂ] ℂ :=
  QuadraticAlgebra.lift ⟨w-z, by simp [smul_eq_mul]⟩

/-- In actual re/im coordinates these are genuine algebra maps
(a,b) ↦ a and (a,b) ↦ a+(w-z)b respectively. -/
theorem complexFibreOriginalDoublePoint_evalFirst_apply
    (z w : ℂ) (q : QuadraticAlgebra ℂ (0 : ℂ) (w-z)) :
    complexFibreOriginalDoublePoint_evalFirst z w q = q.re := by
  change q.re • (1:ℂ) + q.im • (0:ℂ) = q.re
  simp

theorem complexFibreOriginalDoublePoint_evalSecond_apply
    (z w : ℂ) (q : QuadraticAlgebra ℂ (0 : ℂ) (w-z)) :
    complexFibreOriginalDoublePoint_evalSecond z w q =
      q.re + (w-z)*q.im := by
  change q.re • (1:ℂ) + q.im • (w-z) = q.re + (w-z)*q.im
  simp [smul_eq_mul, mul_comm]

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

local instance originalDoublePointEndSectionAlgebra :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

/-- The FIRST endpoint of the ACTUAL original quadratic quotient
is exactly the original affine geometric point homomorphism E_z,
not a new chosen residue map. -/
theorem complexFibreOriginalDoublePoint_evalFirst_original :
    (complexFibreOriginalDoublePoint_evalFirst z w).comp
      (complexFibreOriginalDoublePointAlgHom
        C σ hSmooth p W i a hW r z w hz hw) =
      complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z := by
  apply AlgHom.ext
  intro s
  rw [AlgHom.comp_apply,
    complexFibreOriginalDoublePoint_evalFirst_apply]
  exact congrArg Prod.fst
    (complexFibreOriginalLengthTwoEvaluation_apply
      C σ hSmooth p W i a hW r z w hz s)


/-- The SECOND endpoint of the SAME ACTUAL original quadratic quotient
is exactly the other genuine affine geometric point evaluator E_w.
The divided-difference equation supplies the comparison for all
pairs, even at collision, with no distinctness hypothesis. -/
theorem complexFibreOriginalDoublePoint_evalSecond_original :
    (complexFibreOriginalDoublePoint_evalSecond z w).comp
      (complexFibreOriginalDoublePointAlgHom
        C σ hSmooth p W i a hW r z w hz hw) =
      complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r w := by
  apply AlgHom.ext
  intro s
  rw [AlgHom.comp_apply,
    complexFibreOriginalDoublePoint_evalSecond_apply]
  let E := complexFibrePrincipalChartEvaluationAlgHom
    C σ hSmooth p W i a hW r
  let T := complexFibreOriginalLengthTwoEvaluation
    C σ hSmooth p W i a hW r z w hz
  change (T s).1 + (w-z)*(T s).2 = E w s
  rw [complexFibreOriginalLengthTwoEvaluation_apply]
  have h := sub_smul_dslope (fun x => E x s) z w
  have h' : (w-z) * dslope (fun x => E x s) z w =
      E w s - E z s := by
    simpa only [smul_eq_mul] using h
  rw [h']
  ring

end ArithCoh.Archimedean
