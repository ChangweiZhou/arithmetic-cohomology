import FaltingsRRHorizontalTensorPointDeterminant

/-! SOURCE ONLY / UNCOMPILED. The actual same-functional point determinant
companion supplies the exact cross-multiplication equation. Its logarithm
cancels the finite equal-cokernel determinant defect. No norm or isometry
assumption is introduced. All named companion bodies are source-written;
Lean elaboration and kernel validation remain deferred. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SerreLambda ArithCoh.Archimedean
open scoped Classical BigOperators
local macro "tensorDegree%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X] (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M)
local notation "LM" => sheafTensor L M
local notation "hLM" => sheafTensor_locallyRankOne L M hL hM

theorem actualRRNormTensor_archimedean_defect (σ : K →+* ℂ)
    (dL : ∀ q : ComplexRationalPoint C σ, (tensorDegree% ActualRRPointGreenDatum) C σ L q)
    (dM : ∀ q : ComplexRationalPoint C σ, (tensorDegree% ActualRRPointGreenDatum) C σ M q) :
    Real.log (actualRRDatumRestrictionFrameNorm C E LM hLM σ
      (fun q => (tensorDegree% actualRRTensorPointGreenDatum) C σ L M hL hM q (dL q) (dM q))) -
      Real.log (actualRRDatumRestrictionFrameNorm C E L hL σ dL) -
      Real.log (actualRRDatumRestrictionFrameNorm C E M hM σ dM) +
      Real.log (actualRRRestrictionUnitFrameNorm C E σ) =
    Real.log ‖σ (actualRRNormTensorProductDeterminant C E L M hL hM)‖ -
      Real.log ‖σ (actualRRNormTensorRightDeterminant C E L M hL hM)‖ := by
  have h := congrArg Real.log (actualRRNormTensor_frameNorm_cross_mul C E L M hL hM σ dL dM)
  have hL0 := ne_of_gt (actualRRDatumRestrictionFrameNorm_pos C E L hL σ dL)
  have hM0 := ne_of_gt (actualRRDatumRestrictionFrameNorm_pos C E M hM σ dM)
  have hLM0 := ne_of_gt (actualRRDatumRestrictionFrameNorm_pos C E LM hLM σ
    (fun q => (tensorDegree% actualRRTensorPointGreenDatum) C σ L M hL hM q (dL q) (dM q)))
  have hU0 := ne_of_gt (actualRRRestrictionUnitFrameNorm_pos C E σ)
  have hdR : ‖σ (actualRRNormTensorRightDeterminant C E L M hL hM)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((map_ne_zero σ).mpr (actualRRNormTensorRightDeterminant_ne_zero C E L M hL hM))
  have hdP : ‖σ (actualRRNormTensorProductDeterminant C E L M hL hM)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((map_ne_zero σ).mpr (actualRRNormTensorProductDeterminant_ne_zero C E L M hL hM))
  rw [Real.log_mul (mul_ne_zero hLM0 hU0) hdR, Real.log_mul hLM0 hU0,
    Real.log_mul (mul_ne_zero hL0 hM0) hdP, Real.log_mul hL0 hM0] at h
  linarith

/-- Actual numerical norm multiplicativity for the original coordinate
product and coefficient product. It is not inferred from a Picard equality. -/
theorem actualRRDatumRestrictionDegree_tensor
    (dL : ∀ (w : InfinitePlace K) (q : ComplexRationalPoint C w.embedding),
      (tensorDegree% ActualRRPointGreenDatum) C w.embedding L q)
    (dM : ∀ (w : InfinitePlace K) (q : ComplexRationalPoint C w.embedding),
      (tensorDegree% ActualRRPointGreenDatum) C w.embedding M q) :
    actualRRDatumRestrictionDegree C E LM hLM
      (fun w q => (tensorDegree% actualRRTensorPointGreenDatum) C w.embedding L M hL hM q
        (dL w q) (dM w q)) =
    actualRRDatumRestrictionDegree C E L hL dL + actualRRDatumRestrictionDegree C E M hM dM := by
  have hf := actualRRNormTensor_finite_defect C E L M hL hM
  have hsum : ∑ w : InfinitePlace K, (w.mult : ℝ) *
        (Real.log (actualRRDatumRestrictionFrameNorm C E LM hLM w.embedding
          (fun q => (tensorDegree% actualRRTensorPointGreenDatum) C w.embedding L M hL hM q
            (dL w q) (dM w q))) -
          Real.log (actualRRRestrictionUnitFrameNorm C E w.embedding)) =
      ∑ w : InfinitePlace K, (w.mult : ℝ) *
        (Real.log (actualRRDatumRestrictionFrameNorm C E L hL w.embedding (dL w)) -
          Real.log (actualRRRestrictionUnitFrameNorm C E w.embedding)) +
      ∑ w : InfinitePlace K, (w.mult : ℝ) *
        (Real.log (actualRRDatumRestrictionFrameNorm C E M hM w.embedding (dM w)) -
          Real.log (actualRRRestrictionUnitFrameNorm C E w.embedding)) +
      ∑ w : InfinitePlace K, (w.mult : ℝ) *
        (Real.log (w (actualRRNormTensorProductDeterminant C E L M hL hM)) -
          Real.log (w (actualRRNormTensorRightDeterminant C E L M hL hM))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have h := actualRRNormTensor_archimedean_defect C E L M hL hM w.embedding (dL w) (dM w)
    rw [InfinitePlace.norm_embedding_eq, InfinitePlace.norm_embedding_eq] at h
    rw [← mul_add, ← mul_add]
    congr 1
    linarith
  simp only [actualRRDatumRestrictionDegree]
  linarith
end ArithCoh.Faltings.RiemannRochConstruction
